"""Independent numerical oracles for typed, checked, distributed slice kernels."""

import json
from math import sqrt
from pathlib import Path
import struct
import sys
import tempfile

from control import bad, example
from launch import Campaign
from native import check, rows, run


PLACEMENT = {"LLVOS_PLACEMENT": "1,3,0,3,0"}  # Rank 2 owns no PIDs.


def values(out):
    return [value for stream in rows(out).values() for _, value in stream]


def fp(x, fmt="d"):
    return "f0x" + struct.pack(">" + fmt, x).hex()


def show(array, count, ty="double"):
    return "".join(f"""  %r{array}{j} = borrow.window read %{array} from {j} count 1 on 0
  %v{array}{j} = window.load {ty} %r{array}{j}
  close %r{array}{j}
  print {ty} %v{array}{j}
""" for j in range(count))


def matrix(c, tools):
    text = example("matmul").replace("  release %C", show("C", 4) + "  release %C")
    expected = [fp(x) for x in (163, 22, 28, 49, 64)]
    image = c.build("gemm", text)
    bc, opt, exe = (c.root / name for name in ("m.bc", "o2.bc", "opt"))
    run([tools / "llvos-as", image[0], "-o", bc], env=c.env)
    run([tools / "llvos-opt", "-O2", bc, "-o", opt], env=c.env)
    run([c.compiler, opt, "-o", exe], env=c.env)
    for n, program, options in [(1, image, {}), (2, image, {}), (4, (opt, exe), PLACEMENT)]:
        out, _, capture = c.launch(program, n, **options)
        check(values(out) == expected, out)

    # An idle rank still participates in the read and holds all leases.
    idle = (capture / "rank-2.llvtrace").read_text().splitlines()[3:]
    check(sum(s.startswith("slice-open ") for s in idle) == 3 and
          any(s.startswith("slice-input ") for s in idle) and
          not any(s.startswith("slice-output ") for s in idle), idle)
    # A missing or corrupted lane is rejected even if stdout is left intact.
    path = capture / "rank-0.llvtrace"
    original = path.read_text()
    for kind in ("slice-input", "slice-output", "slice-stored"):
        lines = original.splitlines()
        i = next(i for i, s in enumerate(lines) if s.startswith(kind + " "))
        data = lines[i + 1].split()
        check(data[0] == "data", data)
        data[-1] = str(int(data[-1]) ^ 1)
        lines[i + 1] = " ".join(data)
        path.write_text("\n".join(lines) + "\n")
        try:
            _, err = run([c.compiler, "--check-traces", opt, 4, capture, "--lifetime"],
                         env=c.settings(**PLACEMENT), success=False)
            check("rank 0" in err, err)
        finally:
            path.write_text(original)

    # Run the same source and optimized carrier through the ORC driver.
    dump = c.root / "dump"
    dump.mkdir()
    for flags in [[image[0]], ["--llvos-broadcast", opt]]:
        env = dict(c.env, **PLACEMENT)
        if opt in flags:
            env["LLVOS_JIT_DUMP"] = str(dump)
        out, _ = run([c.launcher, "-n", 4, tools / "llvos-lli", *flags], env=env)
        check(values(out) == expected, out)
    result, _ = run([c.compiler, "--inspect", opt, 4, 0, "--jit-dump", dump, "--json"],
                    env=dict(c.env, **PLACEMENT))
    report = json.loads(result)
    call = report["calls"][-1]
    check(report["locations"] == "metadata" and call["kernel"]["name"] == "@gemm" and
          call["pids"] == [2] and call["kernel"]["uniform"] == ["i64"] and
          [p["mode"] for p in call["kernel"]["params"]] == ["read", "read", "write"], report)
    check(any(f["name"] in call["functions"] and f["pipelineApplied"]
              for f in report["observation"]["functions"]), report)
    print("Matrix elements, ORC, optimization metadata and trace mutations passed", flush=True)


def tensor(c):
    text = example("tensor-contract")
    checkpoint = "  %combined = merge"
    text = text.replace(checkpoint, show("result", 4) + show("gradient", 4) + checkpoint)
    a = range(1, 13)
    y = [sum(a[(i * 3 + k) * 2 + j] * (k + 1) for k in range(3))
         for i in range(2) for j in range(2)]
    grad = [x + i + 5 for i, x in enumerate(y)]
    expected = [fp(x) for x in [sum(y), sum(grad), *y, *grad]]
    for mode in ("alloc", "alloc.shared"):
        source = text.replace("alloc double", mode + " double")
        image = c.build("tensor-" + mode, source)
        for n, options in [(1, {}), (4, PLACEMENT)]:
            out, _, _ = c.launch(image, n, **options)
            check(values(out) == expected, out)
    print("Strided contraction, split views and redistribution of write/add outputs passed", flush=True)


ACCUMULATE = """llo 1
system @s = ring 5
define kernel @contribute(add float %a, float %delta) {
  accumulate float %delta to %a
  ret void
}
define llo @boot() {
  %a = alloc float 3 across all
  %unit = fptrunc double 1.0 to float
  %x = launch @contribute(%a, 33554432.0)
  %y = launch @contribute(%a, -33554432.0)
  %z = launch @contribute(%a, %unit)
  wait %z
  wait %y
  wait %x
  %read = borrow.window read %a on 0
  %r.field, %r = reduce.fadd float %read on all
  close %read
  print float %r.field
  release %a
  ret void
}
"""


def special_values(c, tools):
    # The copied signaling NaN keeps every bit. A narrowing conversion
    # canonicalizes it. Both paths preserve the sign of a negative zero.
    text = """llo 1
system @s = ring 5
define kernel @seed(write double %a, double %payload) {
  %first = icmp eq i64 %index, 0
  %x = select i1 %first, double %payload, double -0.0
  store double %x to %a
  ret void
}
define kernel @classify(read double %a, write double %copy, write float %small, write i64 %flag) {
entry:
  %x = load double %a, %index
  %y = fptrunc double %x to float
  %nan = fcmp uno double %x, %x
  br i1 %nan, label %unordered, label %ordered
unordered:
  store i64 1 to %flag
  store float %y to %small
  store double %x to %copy
  ret void
ordered:
  store double %x to %copy
  store float %y to %small
  store i64 0 to %flag
  ret void
}
define llo @boot() {
  %a = alloc double 2 across all
  %b = alloc double 2 across all
  %c = alloc float 2 across all
  %d = alloc i64 2 across all
  %seed = launch @seed(%a, f0xfff0000000001234)
  wait %seed
  %k = launch @classify(%a, %b, %c, %d)
  wait %k
""" + show("b", 2) + show("c", 2, "float") + show("d", 2, "i64") + """  release %a
  release %b
  release %c
  release %d
  ret void
}
"""
    path, bc, exe = (c.root / name for name in ("special.llo", "special.bc", "special"))
    path.write_text(text)
    run([tools / "llvos-opt", "-O2", path, "-o", bc], env=c.env)
    run([c.compiler, bc, "-o", exe], env=c.env)
    out, _, _ = c.launch((bc, exe), 4, **PLACEMENT)
    check(values(out) == ["f0xfff0000000001234", fp(-0.), "f0x7fc00000", fp(-0., "f"), 1, 0], out)
    print("Mixed output types, both returns, copied NaN, conversion and negative zero passed", flush=True)


def accumulation(c):
    # ((2**25 - 2**25) + 1) == 1. Reversing the launch order of the
    # first two additions relative to the last changes single rounding.
    for i, waits in enumerate([("z", "y", "x"), ("x", "z", "y")]):
        text = ACCUMULATE.replace("wait %z\n  wait %y\n  wait %x",
                                  "\n  ".join("wait %" + k for k in waits))
        image = c.build(f"accum-{i}", text)
        out, _, _ = c.launch(image, 4, **PLACEMENT)
        check(values(out) == [fp(3, "f")] * 5, out)
    bad(c, ACCUMULATE.replace("  wait %x", "  %early = borrow.window read %a on 0\n  wait %x"),
        "uncommitted accumulation epoch")
    bad(c, ACCUMULATE.replace("  wait %x", "  release %a\n  wait %x"), "wait %x")
    bad(c, ACCUMULATE.replace("  wait %x", "  %early = borrow.window add %a on 0\n  wait %x"),
        "uncommitted accumulation epoch")
    print("Overlapping additive tickets, delayed visibility and dynamic float scalars passed", flush=True)


REVERSE = """llo 1
system @s = ring 5
define kernel @reverse(read i64 %src, write i64 %dst, i64 %n) {
  %tail = sub i64 %n, 1
  %j = sub i64 %tail, %index
  %v = load i64 %src, %j
  store i64 %v to %dst
  ret void
}
define kernel @identity.each(write i64 %dst) {
  %absolute = add i64 %dst.base, %index
  %result = call i64 @identity(i64 %absolute)
  store i64 %result to %dst
  ret void
}

define llo @boot(i64 %N) {
  %src = alloc i64 %N across all
  %dst = alloc i64 %N across all
  %init = launch @identity.each(%src)
  wait %init
  %job = launch @reverse(%src, %dst, %N)
  wait %job
  %w = borrow.window read %dst from 0 count 1 on 0
  %r = window.load i64 %w
  close %w
  print i64 %r
  release %src
  release %dst
  ret void
}
"""


def sizes(c, tools):
    source, job = c.root / "reverse.llo", c.root / "reverse.bc"
    source.write_text(REVERSE)
    run([tools / "llvos-opt", "-O2", source, "-o", job], env=c.env)
    for n in (1, 7, 29):
        capture = c.root / f"N{n}"
        capture.mkdir()
        env = dict(c.env, **PLACEMENT, **{f"LLVOS_{t}_TRACE": str(capture)
                   for t in ("PROTOCOL", "WINDOW", "LIFETIME")})
        arg = f"--llvos-arg=N={n}"
        out, _ = run([c.launcher, "-n", 4, tools / "llvos-lli", job, arg], env=env)
        check(values(out) == [n - 1], out)
        run([c.compiler, "--check-traces", source, 4, capture, "--lifetime", arg], env=env)
    print("Runtime slice lengths, direct boot scalars and parameter replay passed", flush=True)


def chunked(c):
    # The first output belongs only to rank 0. Rank 1 supplies the input
    # and receives the second output, while rank 2 has no shards. All
    # transfers cross the adapter's 65,536-word broadcast boundary.
    n = 65539
    text = f"""llo 1
system @pair = ring 2
define kernel @both(write i64 %left, read i64 %src, add i64 %right) {{
  %top = sub i64 %src.len, 1
  %j = sub i64 %top, %index
  %x = load i64 %src, %j
  %y = mul i64 %x, 3
  accumulate i64 %y to %right
  store i64 %x to %left
  ret void
}}
define kernel @identity.each(write i64 %dst) {{
  %absolute = add i64 %dst.base, %index
  %result = call i64 @identity(i64 %absolute)
  store i64 %result to %dst
  ret void
}}

define llo @boot() {{
  %a = alloc i64 {2*n} across all
  %b = alloc i64 {2*n} across all
  %t = launch @identity.each(%a)
  %l, %r = split %b at {n}
  wait %t
  %s = launch @both(%l, %a, %r)
  wait %s
  %p = borrow.window read %l on 0
  %x = reduce.add i64 %p
  close %p
  print i64 %x
  %q = borrow.window read %r on 0
  %y = reduce.add i64 %q
  close %q
  print i64 %y
  %b2 = merge %l, %r
  release %b2
  release %a
  ret void
}}"""
    path, exe = c.build("both", text)
    total = sum(range(n, 2*n))
    for cmd in ([c.compiler, "--run-ref", path, 3], [c.launcher, "-n", 3, exe]):
        out, _ = run(cmd, env=c.settings())
        check(values(out) == [total, 3*total], out)
    print("Chunked inputs and output-only owners passed", flush=True)


def repeated(c):
    # Reuse the same static call sites under a back edge. Uniform values
    # must be refreshed, with new dynamic leases, on each iteration.
    text = """llo 1
system @s = ring 5
define kernel @scaled(read double %src, add double %dst, double %scale) {
  %x = load double %src, %index
  %v = fmul double %x, %scale
  accumulate double %v to %dst
  ret void
}
define double @copy(double %x) {
  ret double %x
}
define kernel @copy.each(write double %dst, double %value) {
  %result = call double @copy(double %value)
  store double %result to %dst
  ret void
}

define llo @boot() {
entry:
  %a = alloc double 7 across all
  %b = alloc double 7 across all
  %init = launch @copy.each(%a, 4.0)
  wait %init
  br label %again
again:
  %scale = phi double [ 1.0, %entry ], [ %next, %again ]
  %next = fmul double %scale, 0.5
  %first = launch @scaled(%a, %b, %scale)
  %second = launch @scaled(%a, %b, %next)
  wait %second
  wait %first
  %done = fcmp olt double %next, 0.25
  br i1 %done, label %end, label %again
end:
  %w = borrow.window read %b on 0
  %x = reduce.fadd double %w
  close %w
  print double %x
  release %a
  release %b
  ret void
}
"""
    image = c.build("repeated", text)
    out, _, _ = c.launch(image, 4, **PLACEMENT)
    check(values(out) == [fp(7 * 4 * (1 + .5 + .25) * 1.5)], out)
    print("Repeated slice calls, concurrent reads and per-iteration additive epochs passed", flush=True)


def richardson(c, tools):
    # Combine the three features in one solve, with loop-carried region
    # ownership, floating boot arguments and idle physical ranks.
    path, job = c.root / "solve.llo", c.root / "solve.bc"
    path.write_text(example("richardson"))
    run([tools / "llvos-opt", "-O2", path, "-o", job], env=c.env)
    for case, (rate, tol) in enumerate(((0.25, 1e-6), (0.3, 1e-9), (0., 0.))):
        x = y = 0.
        for i in range(101):
            a, b = 6 - (4*x + y), 7 - (x + 3*y)
            norm = sqrt(a*a + b*b)
            if norm <= tol or i == 100:
                break
            x, y = x + rate*a, y + rate*b
        flags = [f"--llvos-arg=rate={rate}", f"--llvos-arg=tol={tol}"]
        capture = c.root / f"solver-{case}"
        capture.mkdir()
        env = dict(c.env, **PLACEMENT, **{f"LLVOS_{t}_TRACE": str(capture)
                   for t in ("PROTOCOL", "WINDOW", "LIFETIME")})
        out, _ = run([c.launcher, "-n", 4, tools / "llvos-lli", "--llvos-broadcast", job, *flags], env=env)
        check(values(out) == [i, fp(norm), fp(x), fp(y)], (out, i, norm, x, y))
        run([c.compiler, "--check-traces", path, 4, capture, "--lifetime", *flags], env=env)
    print("Richardson iteration and exact residuals through convergence and the iteration cap passed", flush=True)


def rejected(c):
    m = example("matmul")
    for old, new, why in [
            ("%C, 3)", "%A, 3)", "conflict"),
            ("write double %c,", "add double %c,", "requires write"),
            ("write double %c,", "write float %c,", "type mismatch"),
            ("%C, 3)", "%C, %rank)", "rank-dependent"),
            ("load double %a,", "load double %c,", "requires read"),
            ("store double %acc to %c", "store double %acc to %a", "requires write"),
            ("store double %acc to %c", "accumulate double %acc to %c", "requires add"),
            ("store double %acc to %c", "", "missing kernel output"),
            ("store double %acc to %c", "store double %acc to %c\n  store double 0.0 to %c", "duplicate"),
            ("  wait %t", "  release %A\n  wait %t", "wait %t"),
            ("  wait %t", "  %w2 = borrow.window read %C on 0\n  wait %t", "wait %t"),
            ("load double %a, %ai", "load double %a, %sum", "type or dominance"),
            ("fmul double", "fmul fast double", "fast"),
            ("  wait %t", "  wait %t\n  wait %t", "no pending operation")]:
        check(old in m, old)
        bad(c, m.replace(old, new), why)
    t = example("tensor-contract")
    bad(c, t.replace("split %outputs at 4", "split %outputs at 3"), "equal lengths")
    bad(c, t.replace("%gradient)", "%result)"), "conflict")
    bad(c, t.replace("%gradient)", "%tensor)"), "equal lengths")
    print("Slice permissions, output coverage, aliasing and early access rejection passed", flush=True)


def faults(c):
    # Check faults on a subset of the owners and on every owner. All
    # ranks must agree on the first failing *logical* output.
    src = REVERSE.replace("@boot(i64 %N)", "@boot()").replace("%N", "7")
    for name, expr, reason in [
            ("oob", "add i64 %index, 3", "lane 4: argument 1: index 7 outside slice of length 7"),
            ("zero", "urem i64 5, %index", "lane 0: division by zero"),
            ("divide", "udiv i64 3, 0", "lane 0: division by zero"),
            ("loop", None, "lane 6: kernel block visit limit exceeded")]:
        if expr is None:
            text = src.replace("  %tail = sub i64 %n, 1", """entry:
  %stuck = icmp eq i64 %index, 6
  br label %repeat
repeat:
  br i1 %stuck, label %repeat, label %ok
ok:
  %tail = sub i64 %n, 1""")
        else:
            text = src.replace("sub i64 %tail, %index", expr)
        path, exe = c.build(name, text)
        _, err = run([c.compiler, "--run-ref", path, 4], env=c.env, success=False)
        check(reason in err, err)
        out, err = run([c.launcher, "-n", 4, exe], env=c.settings(**PLACEMENT),
                       success=False, expected_exit=2, limit=30)
        check(not out and err.count(reason) == 1, (out, err))
    print("Coordinated bounds, zero-divisor and nontermination rejection passed", flush=True)


def main(c):
    tools = Path(c.env["LLVOS_LINK_CONFIG"]).parent / "bin"
    matrix(c, tools)
    tensor(c)
    accumulation(c)
    special_values(c, tools)
    sizes(c, tools)
    chunked(c)
    repeated(c)
    richardson(c, tools)
    rejected(c)
    faults(c)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="llvos-slices-") as tmp:
        main(Campaign(Path(tmp), *map(Path, sys.argv[1:])))
