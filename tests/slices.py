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


def show(array, count, ty="f64"):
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
          call["pids"] == [2] and call["kernel"]["uniform"] == "i64" and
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
        source = text.replace("alloc f64", mode + " f64")
        image = c.build("tensor-" + mode, source)
        for n, options in [(1, {}), (4, PLACEMENT)]:
            out, _, _ = c.launch(image, n, **options)
            check(values(out) == expected, out)
    print("Strided contraction, split views and redistribution of write/add outputs passed", flush=True)


ACCUMULATE = """system @s = ring 5
define kernel @contribute(add f32 %a, f32 %delta) {
  accumulate f32 %delta to %a
  ret void
}
define llo @boot() {
  %a = alloc f32 3 across all
  %unit = fptrunc f64 1.0 to f32
  %x = launch @contribute(add f32 %a, f32 33554432.0)
  %y = launch @contribute(add f32 %a, f32 -33554432.0)
  %z = launch @contribute(add f32 %a, f32 %unit)
  wait %z
  wait %y
  wait %x
  %read = borrow.window read %a on 0
  %r = window.sum f32 %read on all
  close %read
  print f32 %r
  release %a
  ret void
}
"""


def special_values(c, tools):
    # The copied signaling NaN keeps every bit. A narrowing conversion
    # canonicalizes it. Both paths preserve the sign of a negative zero.
    text = """system @s = ring 5
define kernel @seed(write f64 %a, f64 %payload) {
  %first = icmp eq i64 %index, 0
  %x = select i1 %first, f64 %payload, f64 -0.0
  store f64 %x to %a
  ret void
}
define kernel @classify(read f64 %a, write f64 %copy, write f32 %small, write i64 %flag) {
entry:
  %x = load f64 %a, %index
  %y = fptrunc f64 %x to f32
  %nan = fcmp uno f64 %x, %x
  br i1 %nan, label %unordered, label %ordered
unordered:
  store i64 1 to %flag
  store f32 %y to %small
  store f64 %x to %copy
  ret void
ordered:
  store f64 %x to %copy
  store f32 %y to %small
  store i64 0 to %flag
  ret void
}
define llo @boot() {
  %a = alloc f64 2 across all
  %b = alloc f64 2 across all
  %c = alloc f32 2 across all
  %d = alloc i64 2 across all
  %seed = launch @seed(write f64 %a, f64 f0xfff0000000001234)
  wait %seed
  %k = launch @classify(read f64 %a, write f64 %b, write f32 %c, write i64 %d)
  wait %k
""" + show("b", 2) + show("c", 2, "f32") + show("d", 2, "i64") + """  release %a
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


REVERSE = """system @s = ring 5
define kernel @reverse(read i64 %src, write i64 %dst, i64 %n) {
  %tail = sub i64 %n, 1
  %j = sub i64 %tail, %index
  %v = load i64 %src, %j
  store i64 %v to %dst
  ret void
}
define llo @boot(i64 %N) {
  %src = alloc i64 %N across all
  %dst = alloc i64 %N across all
  %init = launch @identity(i64 %index) write %src
  wait %init
  %job = launch @reverse(read i64 %src, write i64 %dst, i64 %N)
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
    text = f"""system @pair = ring 2
define kernel @both(write i64 %left, read i64 %src, add i64 %right) {{
  %top = sub i64 %src.len, 1
  %j = sub i64 %top, %index
  %x = load i64 %src, %j
  %y = mul i64 %x, 3
  accumulate i64 %y to %right
  store i64 %x to %left
  ret void
}}
define llo @boot() {{
  %a = alloc i64 {2*n} across all
  %b = alloc i64 {2*n} across all
  %t = launch @identity(i64 %index) write %a
  %l, %r = split %b at {n}
  wait %t
  %s = launch @both(write i64 %l, read i64 %a, add i64 %r)
  wait %s
  %p = borrow.window read %l on 0
  %x = window.sum i64 %p
  close %p
  print i64 %x
  %q = borrow.window read %r on 0
  %y = window.sum i64 %q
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
    text = """system @s = ring 5
define kernel @scaled(read f64 %src, add f64 %dst, f64 %scale) {
  %x = load f64 %src, %index
  %v = fmul f64 %x, %scale
  accumulate f64 %v to %dst
  ret void
}
define f64 @copy(f64 %x) {
  ret f64 %x
}
define llo @boot() {
entry:
  %a = alloc f64 7 across all
  %b = alloc f64 7 across all
  %init = launch @copy(f64 4.0) write %a
  wait %init
  br label %again
again:
  %scale = phi f64 [ 1.0, %entry ], [ %next, %again ]
  %next = fmul f64 %scale, 0.5
  %first = launch @scaled(read f64 %a, add f64 %b, f64 %scale)
  %second = launch @scaled(read f64 %a, add f64 %b, f64 %next)
  wait %second
  wait %first
  %done = fcmp olt f64 %next, 0.25
  br i1 %done, label %end, label %again
end:
  %w = borrow.window read %b on 0
  %x = window.sum f64 %w
  close %w
  print f64 %x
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
            ("write f64 %C,", "write f64 %A,", "conflict"),
            ("write f64 %C,", "add f64 %C,", "requires write"),
            ("write f64 %C,", "write f32 %C,", "requires write"),
            ("i64 3)", "i64 %rank)", "rank-dependent"),
            ("load f64 %a,", "load f64 %c,", "requires read"),
            ("store f64 %acc to %c", "store f64 %acc to %a", "requires write"),
            ("store f64 %acc to %c", "accumulate f64 %acc to %c", "requires add"),
            ("store f64 %acc to %c", "", "missing kernel output"),
            ("store f64 %acc to %c", "store f64 %acc to %c\n  store f64 0.0 to %c", "duplicate"),
            ("  wait %t", "  release %A\n  wait %t", "wait %t"),
            ("  wait %t", "  %w2 = borrow.window read %C on 0\n  wait %t", "wait %t"),
            ("load f64 %a, %ai", "load f64 %a, %sum", "type or dominance"),
            ("fmul f64", "fmul fast f64", "fast"),
            ("  wait %t", "  wait %t\n  wait %t", "no pending operation")]:
        check(old in m, old)
        bad(c, m.replace(old, new), why)
    t = example("tensor-contract")
    bad(c, t.replace("split %outputs at 4", "split %outputs at 3"), "equal lengths")
    bad(c, t.replace("add f64 %gradient)", "add f64 %result)"), "conflict")
    bad(c, t.replace("add f64 %gradient)", "add f64 %tensor)"), "equal lengths")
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
