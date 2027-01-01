#!/usr/bin/env python3
"""Compare FP reference, LLVM/MPI and replay against fixed IEEE 754 bit patterns."""

import json
from pathlib import Path
import re
import struct
import sys
import tempfile

from launch import Campaign
from control import bad
from native import ROOT, check, rows, run


def workers(c, assembler):
    for bad in ("0.1", "f0x3DCCCCCD", "f0x3dccccd", "f0x03dcccccd", "f0x3dcccccd 0.1"):
        try:
            rows(f"rank=0 pid=0 site=0 result={bad}")
        except AssertionError:
            continue
        raise AssertionError(f"malformed FP result accepted: {bad}")

    defs = ["llo 1", "system @one = ring 1"]
    boot = ["define llo @boot() {"]
    expected = []

    def case(src, value, bits, *steps, singleton=False):
        i = len(expected)
        dst = "float" if len(bits) == 8 else "double"
        defs.append(f"define {dst} @w{i}({src} %x) {{")
        defs.extend(f"%v{j} = {expr}" for j, expr in enumerate(steps))
        result = f"%v{len(steps)-1}" if steps else "%x"
        defs.extend([f"ret {dst} {result}", "}"])
        boot.append(f"%job{i} = spawn @w{i}({src} {value}) on all")
        expected.append((i, "f0x" + bits))
        if singleton:
            # A one-PID tree performs no arithmetic, even on a signaling NaN.
            boot.extend([f"%x{i} = wait %job{i}", f"print {dst} %x{i}",
                         f"%r{i} = reduce.fadd {dst} %x{i}", f"print {dst} %r{i}"])
            expected.append((i+1, "f0x" + bits))
        else:
            boot.append(f"wait %job{i}")

    # Both inputs lie just above a binary32 halfway point. Rounding via double
    # would give the lower neighbor in each case.
    case("float", "1.0000000596046447753906250000001", "3f800001")
    case("float", "1.000000059604644775390625", "3f800000")
    case("float", "1.000000178813934326171875", "3f800002")
    case("i64", 2**63 + 2**39 + 1, "5f000001", "uitofp i64 %x to float")
    case("i64", 2**53 + 2**29 + 1, "5a000001", "uitofp i64 %x to float")
    case("i64", 2**53 + 2**29 + 1, "5a000000",
         "uitofp i64 %x to double", "fptrunc double %v0 to float")
    case("i64", 2**64-1, "43f0000000000000", "uitofp i64 %x to double")
    case("double", "1.000000059604644775390625", "3f800000", "fptrunc double %x to float")
    case("double", "-0.0", "80000000", "fptrunc double %x to float")
    case("float", "f0xffa01234", "7ff8000000000000", "fpext float %x to double")
    case("double", "f0xfff0000000001234", "7fc00000", "fptrunc double %x to float")
    for ty, tiny, tenth, third, nan, canonical, a, b in [
        ("float", "1.0e-45", "3dcccccd", "3eaaaaab", "ffa01234", "7fc00000",
         "3f800001", "3f7ffffe"),
        ("double", "5.0e-324", "3fb999999999999a", "3fd5555555555555", "fff0000000001234",
         "7ff8000000000000", "3ff0000000000001", "3feffffffffffffe"),
    ]:
        width = len(tenth)
        suffix = "f32" if ty == "float" else "f64"
        defs.append(f"declare {ty} @llvm.sqrt.{suffix}({ty})")
        neginf = "ff800000" if ty == "float" else "fff0000000000000"
        for literal, bits in [("0.1", tenth), ("-0.0", "8".ljust(width, "0")),
                              (tiny, "1".zfill(width)), ("f0x" + neginf, neginf)]:
            case(ty, literal, bits)
            case(ty, "f0x" + bits, bits)
        case(ty, "f0x" + nan, nan, singleton=True)
        inf = "7f800000" if ty == "float" else "7ff0000000000000"
        for literal, bits in [("0.0", "0"*width), ("-0.0", "8".ljust(width, "0")),
                              ("-1.0", canonical), ("f0x" + neginf, canonical),
                              ("f0x" + inf, inf), ("f0x" + nan, canonical),
                              (tiny, "1a3504f3" if ty == "float" else "1e60000000000000"),
                              ("2.0", "3fb504f3" if ty == "float" else "3ff6a09e667f3bcd")]:
            case(ty, literal, bits, f"call {ty} @llvm.sqrt.{suffix}({ty} %x)")
        case(ty, tiny, "2".zfill(width), f"fadd {ty} %x, %x")
        case(ty, "-" + tiny, "8".ljust(width, "0"), f"fdiv {ty} %x, 2.0")
        case(ty, "1.0", third, f"fdiv {ty} %x, 3.0")
        case(ty, "-0.0", neginf, f"fdiv {ty} 1.0, %x")
        case(ty, "0.0", canonical, f"fdiv {ty} %x, %x")
        case(ty, "0.0", canonical, f"fmul {ty} f0x{neginf}, %x")
        case(ty, "f0x" + neginf, canonical, f"fsub {ty} %x, %x")
        for op in ("fadd", "fsub", "fmul", "fdiv"):
            case(ty, "f0x" + nan, canonical, f"{op} {ty} %x, 1.0")
        for op in ("fadd", "fmul"):
            case(ty, "f0x" + nan, canonical, f"{op} {ty} 1.0, %x")
        # (1+epsilon)*(1-epsilon) rounds to one before the subtraction.
        case(ty, "f0x" + a, "0" * width, f"fmul {ty} %x, f0x{b}", f"fsub {ty} %v0, 1.0")

    # More than 32 instructions take the worker-pool path.
    chain = ["fadd double %x, 1.0"] + [f"fadd double %v{i}, 1.0" for i in range(32)]
    case("double", "0.5", "4040c00000000000", *chain)
    case("double", "f0xfff0000000001234", "7ff8000000000000", *chain)
    image = c.build("workers", "\n".join([*defs, *boot, "ret void", "}", ""]))
    out, _, _ = c.launch(image, 2)
    check(rows(out) == {(0, 0): expected}, (out, expected))
    ir, _ = run([c.compiler, "--emit-llvm", image[0], 2, 0], env=c.env)
    ll = c.root / "workers.ll"
    ll.write_text(ir)
    run([assembler, ll, "-o", c.root / "workers.bc"])
    check(not re.search(r"\b(fast|reassoc|contract|nnan|ninf|nsz|arcp|afn)\b|llvm\.fm(a|uladd)", ir), ir)
    workers = re.findall(r"define internal i64 @worker\d+\(.*?\n\}", ir, re.S)
    check(workers and all(body.count("fcmp uno") <= 1 for body in workers), ir)
    check(any(body.count("fadd double") == 33 and body.count("fcmp uno") == 1
              for body in workers), ir)
    for ty in ("f32", "f64"):
        check(ir.count(f"@llvm.sqrt.{ty}(") == 9, ir)
    for op in ("fadd", "fsub", "fmul", "fdiv", "uitofp", "fpext", "fptrunc"):
        check(f" {op} " in ir, f"missing {op} in worker IR")


def float_helpers(c):
    def reject(text, reason):
        path = c.root / "bad-worker.llo"
        path.write_text(text)
        report, _ = run([c.compiler, "--check", path, "--json"], env=c.env, success=False)
        check(reason in report, report)

    source = (ROOT / "examples/sqrt-loop.llo").read_text()
    image = c.build("roots", source)
    for n, opts in [(1, {}), (3, {}), (4, {"LLVOS_PLACEMENT": "2,0,3,0,2"})]:
        out, _, _ = c.launch(image, n, **opts)
        by_pid = {pid: v for (_, pid), v in rows(out).items()}
        check(by_pid == {0: [(0, "f0x4000000000000000")], 2: [(4, "f0x40320e8a294caf76")]}, out)
    for old, new, reason in [
            ("fsub double", "fsub fast double", "fast"),
            ("fcmp olt", "fcmp nnan olt", "nnan"),
            ("@llvm.sqrt.", "@llvm.sin.", "without a local definition"),
            ("call double @root", "call double @sixteenth", "recursive"),
            ("@sixteenth(double %x) {", '@sixteenth(double %x) "denormal-fp-math"="positive-zero" {',
             "unsupported function attribute")]:
        reject(source.replace(old, new), reason)

    # An LLO forward call, an identity helper and an unused arithmetic
    # result. None of the moves may quiet a signaling NaN.
    simple = """llo 1
system @s = ring 1
define float @outer(float %x) {
  %z = call float @mag(float %x)
  %c = call float @copy(float %z)
  ret float %c
}
define float @copy(float %x) {
  %unused = call float @llvm.sqrt.f32(float %x)
  ret float %x
}
define float @mag(float %x) {
  %m = fmul float %x, %x
  %r = call float @llvm.sqrt.f32(float %m)
  ret float %r
}
define llo @boot() {
  %t = spawn @outer(float -3.0) on 0
  wait %t
  %s = spawn @copy(float f0xffa01234) on 0
  wait %s
  ret void
}
"""
    out, _, _ = c.launch(c.build("forward", simple), 2)
    check(rows(out) == {(0, 0): [(0, "f0x40400000"), (1, "f0xffa01234")]}, out)
    reject(simple.replace("call float @mag", "call float @outer"), "recursive")
    reject(simple.replace("call float @mag", "call double @mag"), "expected")
    reject(simple.replace("llvm.sqrt.f32(float", "llvm.sqrt.f32(i64"), "i64")
    reject(simple.replace("call float @mag", "call float @missing"), "@missing")

    defs = ["llo 1", "system @s = ring 1"]
    calls = ["define llo @boot() {"]
    expected = []

    def sample(fn, ty, value, bits):
        k = len(expected)
        calls.extend([f"  %t{k} = spawn @{fn}({ty} {value}) on 0", f"  wait %t{k}"])
        expected.append((k, "f0x" + bits))

    for t, ty, snan, qnan, canonical, tiny, inf, negzero in [
            ("float", "float", "ffa01234", "ffc01234", "7fc00000", "1a3504f3", "7f800000", "80000000"),
            ("double", "double", "fff0000000001234", "fff8000000001234", "7ff8000000000000",
             "1e60000000000000", "7ff0000000000000", "8000000000000000")]:
        defs.append(f"""declare {t} @llvm.sqrt.{ty}({t})
define {t} @sqrt{ty}({t} %x) {{
  %v = call {t} @llvm.sqrt.{ty}({t} %x)
  ret {t} %v
}}
define {t} @choose{ty}({t} %x) {{
entry:
  %unordered = fcmp uno {t} %x, 0.0
  br i1 %unordered, label %copy, label %compute
copy:
  %eq = fcmp oeq {t} %x, %x
  %y = select i1 %eq, {t} f0x{qnan}, {t} %x
  ret {t} %y
compute:
  %z = call {t} @sqrt{ty}({t} %x)
  ret {t} %z
}}
define {t} @phi{ty}({t} %x) {{
entry:
  %v = call {t} @choose{ty}({t} %x)
  %c = fcmp ogt {t} %x, 0.0
  %p = select i1 %c, {t} f0x{snan}, {t} %v
  ret {t} %p
}}
define {t} @literal{ty}({t} %x) {{
  ret {t} f0x{qnan}
}}""")
        for value, bits in [("f0x"+snan, canonical), ("f0x"+qnan, canonical), ("-1.0", canonical),
                            ("-0.0", negzero), ("0.0", "0"*len(inf)), ("f0x"+inf, inf),
                            ("f0x"+"1".zfill(len(inf)), tiny)]:
            sample("sqrt"+ty, ty, value, bits)
        for value, bits in [("f0x"+snan, snan), ("-1.0", canonical), ("-0.0", negzero), ("1.0", snan)]:
            sample("phi"+ty, ty, value, bits)
        sample("literal"+ty, ty, "0.0", qnan)
    defs.append("""define double @convert(i64 %x) {
  %v = uitofp i64 %x to double
  %lo = fptrunc double %v to float
  %y = fpext float %lo to double
  ret double %y
}""")
    sample("convert", "i64", str(2**53 + 2**29 + 1), "4340000000000000")
    image = c.build("float-phi", "\n".join([*defs, *calls, "ret void", "}"]))
    ir, _ = run([c.compiler, "--emit-llvm", image[0], 1, 0], env=c.env)
    workers = re.findall(r"define internal i64 @worker\d+\(.*?\n\}", ir, re.S)
    check(workers and all(body.count(" = select i1 %normalize,") <= 1 for body in workers), ir)
    check("phi i1" in ir and "@choose" not in ir, ir)
    tools = Path(c.env["LLVOS_LINK_CONFIG"]).parent / "bin"
    bc, exe = c.root / "float-phi.bc", c.root / "float-o2"
    run([tools / "llvos-opt", "-O2", image[0], "-o", bc], env=c.env)
    run([c.compiler, bc, "-o", exe], env=c.env)
    for program in (image, (bc, exe)):
        out, _, _ = c.launch(program, 2)
        check(rows(out) == {(0, 0): expected}, (out, expected))
    print("Floating helpers, bounded loop, select, phi and NaN payloads passed", flush=True)


def events(capture, rank, kind):
    lines = (capture / f"rank-{rank}.llvproto").read_text().splitlines()[3:]
    return [tuple(map(int, s.split()[2:])) for s in lines if s.startswith(kind + " ")]


def check_fields(capture, n, owners, fields):
    # Only exactly representable values are packed by the host.
    expected = [(site, pid, int.from_bytes(struct.pack(">" + fmt, x), "big"))
                for site, fmt, xs in fields for pid, x in enumerate(xs)]
    for rank in range(n):
        actual = sorted(events(capture, rank, "published"))
        check(actual == [e for e in expected if owners[e[1]] == rank], (n, rank, actual))


def dots(c):
    example = ROOT / "examples/floating.llo"
    image = c.build("dots", example.read_text())
    fields = [(0, "f", [1, 2, 3, 4]), (1, "f", [2, 3, 4, 5]), (2, "f", [5, 2, 3, 4]),
              (3, "f", [2, 6, 12, 20]), (4, "d", [2, 6, 12, 20]),
              (6, "f", [5, 4, 9, 16]), (7, "d", [5, 4, 9, 16])]
    previous = ROOT / "tests/fixtures/v0.1.1"
    _, err = run([c.compiler, "--check-traces", example, 2, previous, "--lifetime"],
                 env=c.settings(), success=False)
    check("unknown trace format" in err, err)
    for n in (1, 2, 3, 4):
        out, _, capture = c.launch(image, n)
        check(rows(out) == {(0, 0): [(5, "f0x4044000000000000"), (8, "f0x4041000000000000")]}, out)
        check_fields(capture, n, [pid % n for pid in range(4)], fields)


def exchange(c):
    image = c.build("exchange", """llo 1
system @mesh = grid 1 2 periodic rows
define float @single(float %x) {
  ret float %x
}
define double @double(double %x) {
  ret double %x
}
define llo @boot() {
  %a = spawn @single(float f0xffa01234) on all
  %b = spawn @double(double f0xfff0000000001234) on all
  %x = wait %a
  %y = wait %b
  %n, %s, %w, %e = iexchange float %x to neighbors via host
  %d = iexchange double %y to east via host
  wait %d
  wait %e
  wait %w
  wait %s
  wait %n
  %sum = field.add float %x, %x
  %prod = field.mul double %y, %y
  print float %sum
  print double %prod
  %root = reduce.fadd float %x
  print float %root
  ret void
}
""")
    out, _, capture = c.launch(image, 2)
    nan, zero = "f0xffa01234", "f0x00000000"
    expected = {(i, i): [(6, "f0xfff0000000001234" if i else "f0x0000000000000000"),
                         (5, nan if i else zero), (4, zero if i else nan), (3, nan), (2, nan),
                         (7, "f0x7fc00000"), (8, "f0x7ff8000000000000")] for i in range(2)}
    expected[0, 0].append((9, "f0x7fc00000"))
    check(rows(out) == expected, out)
    issued = [(e[0], e[-1]) for e in events(capture, 0, "isend")]
    received = [(e[0], e[-1]) for e in events(capture, 1, "received")]
    check(issued == [(5, 1), (6, 2)] == received[::-1], (issued, received))
    out, _ = run([c.launcher, "-np", 2, image[1]], env=c.settings(), cwd=c.empty)
    check(rows(out) == expected, out)


def identity_image(c):
    # Only the worker signature distinguishes this program from the
    # integer schema. No floating calculation or field operation occurs.
    image = c.build("identity", """llo 1
system @one = ring 1
define float @copy(float %x) {
  ret float %x
}
define llo @boot() {
  %j = spawn @copy(float f0x7f800001) on all
  wait %j
  ret void
}
""")
    out, _, capture = c.launch(image, 1)
    check(rows(out) == {(0, 0): [(0, "f0x7f800001")]}, out)
    sources = {p: p.read_text() for p in capture.glob("rank-0.llv*")}
    for stamp, ok in [("G1 T1 R6 I2", True), ("G1 T5 R1 I1", False), ("1", False)]:
        for trace, text in sources.items():
            trace.write_text(text.replace("G1 T1 R1 I1", stamp))
        run([c.compiler, "--check-traces", image[0], 1, capture, "--lifetime"], env=c.env, success=ok)


def cancellation(ty, large):
    # [1, large, 1, -large, 0] sums to 0 sequentially, 1 pairwise, and 2
    # if the even PIDs and odd PIDs are summed on their respective ranks.
    return f"""define {ty} @terms{ty}(i64 %i) {{
  %a.bit = icmp eq i64 %i, 1
  %a = zext i1 %a.bit to i64
  %b.bit = icmp eq i64 %i, 3
  %b = zext i1 %b.bit to i64
  %c.bit = icmp eq i64 %i, 0
  %c = zext i1 %c.bit to i64
  %d.bit = icmp eq i64 %i, 2
  %d = zext i1 %d.bit to i64
  %e = or i64 %c, %d
  %pos = uitofp i64 %a to {ty}
  %neg = uitofp i64 %b to {ty}
  %unit = uitofp i64 %e to {ty}
  %sign = fsub {ty} %pos, %neg
  %big = fmul {ty} %sign, {large}.0
  %term = fadd {ty} %big, %unit
  ret {ty} %term
}}
"""


def reject_changes(c, image, capture, env):
    # Each edit leaves the published root intact.
    for rank, suffix, kind, index, value in [
        (0, "llvproto", "fp-isend", 10, 1),      # request index
        (2, "llvproto", "fp-irecv", 3, 2),       # stride
        (2, "llvproto", "fp-received", 5, 3),    # right PID
        (2, "llvproto", "fp-received", 9, 2),    # width
        (2, "llvproto", "fp-received", 11, 0),   # bits
        (2, "llvproto", "fp-add", -1, 0),        # rounded partial
        (2, "llvproto", "fp-completed", None, None),
        (2, "llvlife", "fp-retired", -1, 0),     # requests cleared
    ]:
        trace = capture / f"rank-{rank}.{suffix}"
        original = trace.read_text()
        lines = original.splitlines()
        i = next(i for i, s in enumerate(lines) if s.startswith(kind + " "))
        if index is None:
            check(lines[i+1].startswith("fp-received "), lines[i+1])
            lines[i], lines[i+1] = lines[i+1], lines[i]
        else:
            words = lines[i].split()
            check(words[index] != str(value), lines[i])
            words[index] = str(value)
            lines[i] = " ".join(words)
        trace.write_text("\n".join(lines) + "\n")
        try:
            _, err = run([c.compiler, "--check-traces", image[0], 3, capture, "--lifetime"],
                         env=env, success=False)
            check(f"rank {rank}" in err, err)
        finally:
            trace.write_text(original)


def reductions(c):
    source = ("llo 1\nsystem @five = ring 5\n" + cancellation("float", 2**24) + cancellation("double", 2**53)
              + """
define double @minusZero(double %x) {
  ret double %x
}
define llo @boot() {
  %a = spawn @termsfloat(i64 %pid) on all
  %b = spawn @termsdouble(i64 %pid) on all
  %c = spawn @minusZero(double -0.0) on all
  %x = wait %a
  %y = wait %b
  %z = wait %c
  %first = reduce.fadd float %x
  %second = reduce.fadd double %y
  %third = reduce.fadd double %z
  print float %first
  print double %second
  print double %third
  %twice = field.add float %x, %x
  %wide = field.add double %y, %y
  %prod = field.mul double %wide, %y
  ret void
}
""")
    image = c.build("reductions", source)
    # The second placement exchanges in both directions for stride 1 and
    # has one remote edge at each of strides 2 and 4. Rank 1 is always idle.
    for table in ("2,0,2,0,2", "2,0,0,2,0"):
        out, _, capture = c.launch(image, 3, LLVOS_PLACEMENT=table)
        check(rows(out) == {(2, 0): [(3, "f0x3f800000"), (4, "f0x3ff0000000000000"),
                                     (5, "f0x8000000000000000")]}, out)
        # The original fields must remain available after the reduction.
        x = [1, 2**24, 1, -(2**24), 0]
        y = [1, 2**53, 1, -(2**53), 0]
        check_fields(capture, 3, list(map(int, table.split(","))), [
            (0, "f", x), (1, "d", y), (2, "d", [-0.0] * 5),
            (6, "f", [2*v for v in x]), (7, "d", [2*v for v in y]), (8, "d", [2*v*v for v in y])])
        for rank in range(3):
            stages = events(capture, rank, "fp-stage")
            check([e[3] for e in stages] == [1, 2, 4] * 3, stages)
            if rank == 1:
                check(all(e[4:] == (0, 0, 0) for e in stages), stages)
        if table == "2,0,2,0,2":
            reject_changes(c, image, capture, c.settings(LLVOS_PLACEMENT=table))


def rounding_order(c):
    # With epsilon = 2^-23 or 2^-52, the rounded product is 1.
    # Contracting the multiply with the addition of -1 would give -epsilon^2.
    kernels, body = [], []
    for ty, up, down in [("float", "3f800001", "3f7ffffe"),
                         ("double", "3ff0000000000001", "3feffffffffffffe")]:
        for side, scale, op in [("x", up, "fsub"), ("y", down, "fadd")]:
            kernels.append(f"""define {ty} @{side}{ty}(i64 %i) {{
  %zero.bit = icmp eq i64 %i, 0
  %zero = zext i1 %zero.bit to i64
  %one.bit = icmp eq i64 %i, 1
  %one = zext i1 %one.bit to i64
  %a = uitofp i64 %zero to {ty}
  %b = uitofp i64 %one to {ty}
  %v = fmul {ty} %a, f0x{scale}
  %w = {op} {ty} %v, %b
  ret {ty} %w
}}""")
        body.append(f"""  %a{ty} = spawn @x{ty}(i64 %pid) on all
  %b{ty} = spawn @y{ty}(i64 %pid) on all
  %x{ty} = wait %a{ty}
  %y{ty} = wait %b{ty}
  %p{ty} = field.mul {ty} %x{ty}, %y{ty}
  %s{ty} = reduce.fadd {ty} %p{ty}
  print {ty} %s{ty}""")
    # [2^24, 1, -2^24, 0] loses the unit in binary32. Widening the
    # inputs before the first addition preserves it.
    kernels.append("""define float @term(i64 %i) {
  %a.bit = icmp eq i64 %i, 0
  %a = zext i1 %a.bit to i64
  %b.bit = icmp eq i64 %i, 1
  %b = zext i1 %b.bit to i64
  %c.bit = icmp eq i64 %i, 2
  %c = zext i1 %c.bit to i64
  %x = uitofp i64 %a to float
  %y = uitofp i64 %b to float
  %z = uitofp i64 %c to float
  %sign = fsub float %x, %z
  %power = fmul float %sign, 16777216.0
  %v = fadd float %power, %y
  ret float %v
}
define double @wide(float %x) {
  %d = fpext float %x to double
  ret double %d
}""")
    body.append("""  %t = spawn @term(i64 %pid) on all
  %u = wait %t
  %g = spawn @wide(float %u) on all
  %v = wait %g
  %s = reduce.fadd float %u
  %d = reduce.fadd double %v
  print float %s
  print double %d""")
    source = "\n".join(["llo 1", "system @s = ring 4", *kernels, "define llo @boot() {", *body, "ret void", "}"])
    image = c.build("rounding-order", source)
    for n in (1, 2):
        out, _, capture = c.launch(image, n)
        expected = [(3, "f0x00000000"), (7, "f0x0000000000000000"),
                    (10, "f0x00000000"), (11, "f0x3ff0000000000000")]
        check(rows(out) == {(0, 0): expected}, out)
        for site, fmt in [(2, "f"), (6, "d")]:
            products = sorted((pid, v) for r in range(n) for dest, pid, v in
                              events(capture, r, "published") if dest == site)
            wanted = [(pid, int.from_bytes(struct.pack(">" + fmt, v), "big"))
                      for pid, v in enumerate([1, -1, 0, 0])]
            check(products == wanted, products)


def floating_regions(c):
    example = (ROOT / "examples/jacobi-f64.llo").read_text()
    for ty, fmt in [("float", ">f"), ("double", ">d")]:
        for size in [1, 3, 16, 137]:
            # Probe each word at small sizes. The longer spans exercise the
            # vectorized interior and remainder, including remote boundaries.
            indices = range(size) if size < 100 else [0, 1, 16, 27, 28, 55, 56, 100, 135, 136]
            source = example.replace("double", ty).replace(f"{ty} 16 across", f"{ty} {size} across")
            source = source.split("  %w =")[0]
            expected = []
            for i in indices:
                source += f"""  %w{i} = borrow.window read %y from {i} count 1 on 0
  %v{i} = window.load {ty} %w{i}
  close %w{i}
  print {ty} %v{i}
"""
                value = (1 + i + (i + 2 if i+1 < size else 0)) / 2
                expected.append("f0x" + struct.pack(fmt, value).hex())
            source += "  release %y\n  ret void\n}\n"
            image = c.build(f"jacobi-{ty}-{size}", source)
            for ranks in [[0]*5, [0, 1, 0, 1, 0], [3, 0, 3, 2, 2]]:
                out, _, _ = c.launch(image, max(ranks)+1, LLVOS_PLACEMENT=",".join(map(str, ranks)))
                streams = rows(out)
                check(streams.keys() == {(ranks[0], 0)} and
                      [x for _, x in streams[ranks[0], 0]] == expected, out)

        # Copy a signaling NaN exactly, then force arithmetic at both an
        # edge and an interior word. Only the arithmetic canonicalizes it.
        raw, quiet = (("7f800001", "7fc00000") if ty == "float" else
                      ("7ff0000000000001", "7ff8000000000000"))
        body = ["llo 1", "system @s = ring 2", f"define {ty} @copy({ty} %v) {{", f"ret {ty} %v", "}",
                f"""define kernel @init(write {ty} %dst, {ty} %x) {{
  store {ty} %x to %dst
  ret void
}}
define kernel @sum(read {ty} %src, write {ty} %dst) {{
  %left = load.offset {ty} %src, -1
  %right = load.offset {ty} %src, 1
  %v = fadd {ty} %left, %right
  store {ty} %v to %dst
  ret void
}}""", "define llo @boot() {", f"%a = alloc {ty} 32 across all", f"%b = alloc {ty} 32 across all",
                f"%g = launch @init(%a, f0x{raw})", "wait %g",
                f"%j = launch @sum(%a, %b)", "wait %j"]
        for i, (region, offset) in enumerate([("a", 1), ("b", 0), ("b", 7), ("b", 15)]):
            body.extend([f"%w{i} = borrow.window read %{region} from {offset} count 1 on 1",
                         f"%v{i} = window.load {ty} %w{i}", f"close %w{i}", f"print {ty} %v{i}"])
        body.extend(["release %a", "release %b", "ret void", "}"])
        out, _, _ = c.launch(c.build(f"nan-{ty}", "\n".join(body)), 2)
        check([x for _, x in rows(out)[1, 1]] == ["f0x"+raw] + ["f0x"+quiet]*3, out)


def convergence(c):
    source = (ROOT / "examples/jacobi-converge.llo").read_text()
    image = c.build("converge", source)
    for n in (1, 2, 4):
        out, _, _ = c.launch(image, n)
        results = [v for stream in rows(out).values() for _, v in stream]
        check(results.count(7) == 1 and results.count("f0x3f10000000000000") == 4, results)

    source = (ROOT / "examples/region-converge.llo").read_text()
    image = c.build("region-converge", source)
    for n, options in [(1, {}), (3, {}), (4, {"LLVOS_PLACEMENT": "1,1,3,0,3"})]:
        out, _, capture = c.launch(image, n, **options)
        values = [v for stream in rows(out).values() for _, v in stream]
        check(values.count(7) == 1 and values.count("f0x3f117b0000000000") == 5, out)
        if n == 4:
            # The borrower is PID 2 on rank 3. Rank 2 owns no PIDs.
            records = events(capture, 2, "broadcast")
            # One residual per iteration, with no vote reduction for the test.
            check(len(records) == 7 and records[-1][2] == 3, records)
            # Claim that PID 0's owner broadcast the residual. Both
            # the bits and every recorded destination stay unchanged.
            trace = capture / "rank-2.llvproto"
            original = trace.read_text()
            lines = original.splitlines()
            i = next(i for i, s in enumerate(lines) if s.startswith("broadcast "))
            words = lines[i].split()
            check(words[4] == "3", lines[i])
            words[4] = "1"
            lines[i] = " ".join(words)
            trace.write_text("\n".join(lines) + "\n")
            try:
                run([c.compiler, "--check-traces", image[0], n, capture, "--lifetime"],
                    env=c.settings(**options), success=False)
            finally:
                trace.write_text(original)

    integer = """llo 1
system @s = grid 2 2
define kernel @identity.each(write i64 %dst) {
  %absolute = add i64 %dst.base, %index
  %result = call i64 @identity(i64 %absolute)
  store i64 %result to %dst
  ret void
}

define llo @boot() {
  %a = alloc i64 7 across all
  %t = launch @identity.each(%a)
  wait %t
  %w = borrow.window read %a from 2 count 5 on 3
  %s.field, %s = reduce.add i64 %w on all
  close %w
  %more = add i64 %s, 1
  %j = spawn @identity(i64 %more) on all
  wait %j
  print i64 %s.field
  release %a
  ret void
}"""
    out, _, _ = c.launch(c.build("window-replica", integer), 3, LLVOS_PLACEMENT="0,2,0,2")
    check(len(rows(out)) == 4 and all([v for _, v in row] == [21, 20]
                                      for row in rows(out).values()), out)


def region_sums(c):
    for ty, fmt, nan, canonical, minus in [
        ("float", "f", "7f800123", "7fc00000", "80000000"),
        ("double", "d", "7ff0000000000123", "7ff8000000000000", "8000000000000000"),
    ]:
        def rounded(x):
            return struct.unpack(">" + fmt, struct.pack(">" + fmt, x))[0]

        def tree(first, stop):
            row = [rounded(1 / (i+1)) for i in range(first, stop)]
            while len(row) > 1:
                row = [rounded(a+b) for a, b in zip(row[::2], row[1::2])] + (row[-1:] if len(row)%2 else [])
            return "f0x" + struct.pack(">" + fmt, row[0]).hex()

        module = f"""llo 1
system @s = ring PIDS
define {ty} @term({ty} %x) {{
  %d = fadd {ty} %x, 1.0
  %y = fdiv {ty} 1.0, %d
  ret {ty} %y
}}
define {ty} @copy({ty} %x) {{
  ret {ty} %x
}}
define i64 @negative({ty} %x) {{
  %less.bit = fcmp olt {ty} %x, 0.0
  %less = zext i1 %less.bit to i64
  ret i64 %less
}}
define kernel @init(write {ty} %dst, {ty} %v) {{
  store {ty} %v to %dst
  ret void
}}
define kernel @term.each(write {ty} %dst) {{
  %absolute = add i64 %dst.base, %index
  %i = uitofp i64 %absolute to {ty}
  %result = call {ty} @term({ty} %i)
  store {ty} %result to %dst
  ret void
}}

define llo @boot() {{
  %a = alloc {ty} 101 across all
  %init = launch @term.each(%a)
  wait %init
"""
        body = []
        for i, (arg, span) in enumerate([(None, ""), (None, " from 5 count 71"),
                                         ("-0.0", ""), ("f0x" + nan, ""), ("f0x" + nan, " from 9 count 1")]):
            if arg:
                body += [f"%t{i} = launch @init(%a, {arg})", f"wait %t{i}"]
            body += [f"%w{i} = borrow.window read %a{span} on 0 via messages",
                     f"%s{i} = reduce.fadd {ty} %w{i}", f"close %w{i}", f"print {ty} %s{i}"]
        for i, arg in enumerate(["-0.0", "0.0", "f0x" + nan, "-1.0"]):
            body += [f"%test{i} = spawn @negative({ty} {arg}) on 0", f"wait %test{i}"]
        source = module + "\n".join(body + ["release %a", "ret void", "}"])
        expected = [tree(0, 101), tree(5, 76), "f0x" + minus, "f0x" + canonical, "f0x" + nan, 0, 0, 0, 1]
        for pids, sizes in [(7, range(1, 6)), (3, [4]), (1, [2])]:
            image = c.build(f"sum-{ty}-{pids}", source.replace("PIDS", str(pids)))
            for n in sizes:
                options = {"LLVOS_PLACEMENT": "3,0,3,2,1,0,3"} if n == 4 and pids == 7 else {}
                out, _, _ = c.launch(image, n, **options)
                stream, = rows(out).values()
                check([v for _, v in stream] == expected, (ty, n, out, expected))


        # Broadcasting preserves the same pair tree and singleton payload.
        shared = source.replace("PIDS", "7").replace("on 0 via messages", "on 4 via messages")
        shared = re.sub(r"(%s(\d+)) = (reduce.fadd \w+ %w\d+)", r"\1, %value\2 = \3 on all", shared)
        out, _, _ = c.launch(c.build(f"shared-sum-{ty}", shared), 4, LLVOS_PLACEMENT="3,0,3,2,1,0,3")
        check(len(rows(out)) == 7, out)
        for (_, pid), stream in rows(out).items():
            check([v for _, v in stream] == (expected if pid == 0 else expected[:5]), out)


def all_reduce(c):
    # Reuse a cancellation-sensitive tree and compare every replica to the
    # scalar result. Include an idle rank and a nonzero physical root.
    workers = cancellation("float", 2**24) + cancellation("double", 2**53)
    body = []
    for ty in ["i64", "float", "double"]:
        worker = "identity" if ty == "i64" else "terms" + ty
        copy = "identity" if ty == "i64" else "copy" + ty
        if ty != "i64":
            workers += f"define {ty} @{copy}({ty} %x) {{\nret {ty} %x\n}}\n"
        op = "add" if ty == "i64" else "mul"
        red = "add" if ty == "i64" else "fadd"
        body.append(f"""%g{ty} = spawn @{worker}(i64 %pid) on all
%v{ty} = wait %g{ty}
%r{ty} = reduce.{red} {ty} %v{ty}
%a{ty}, %scalar{ty} = reduce.{red} {ty} %v{ty} on all
%p{ty} = field.{op} {ty} %v{ty}, %a{ty}
%e{ty} = iexchange {ty} %a{ty} to next
%j{ty} = spawn @{copy}({ty} %a{ty}) on all
print {ty} %r{ty}
print {ty} %a{ty}
wait %e{ty}
wait %j{ty}""")
    for m in [1, 5, 6]:
        source = "\n".join(["llo 1", f"system @s = ring {m}", workers, "define llo @boot() {", *body, "ret void", "}"])
        image = c.build(f"all-{m}", source)
        for n in [1, 4]:
            ranks = [0 if n == 1 else (3, 0, 2)[i % 3] for i in range(m)]
            options = {"LLVOS_PLACEMENT": ",".join(map(str, ranks))}
            out, _, capture = c.launch(image, n, **options)
            streams = rows(out)
            root = [v for _, v in streams[ranks[0], 0]][::4]
            check(root[0] == m*(m-1)//2, (m, root))
            for pid, rank in enumerate(ranks):
                values = [v for _, v in streams[rank, pid]]
                check(values == [x for x in root for _ in range(3 if pid else 4)], (pid, out))
            if n == 4:
                trace = capture / "rank-1.llvproto"
                lines = trace.read_text().splitlines()
                i = next(i for i, line in enumerate(lines) if line.startswith("broadcast "))
                lines[i] = lines[i].rsplit(" ", 1)[0] + " 999"
                trace.write_text("\n".join(lines) + "\n")
                _, err = run([c.compiler, "--check-traces", image[0], n, capture, "--lifetime"],
                             env=c.settings(**options), success=False)
                check("rank 1" in err and "broadcast" in err, err)


def uniform_registers(c):
    source = (ROOT / "examples/gradient-descent.llo").read_text()
    image = c.build("gradient", source)
    tools = Path(c.env["LLVOS_LINK_CONFIG"]).parent / "bin"
    bc, exe = c.root / "gradient.bc", c.root / "gradient-opt"
    run([tools / "llvos-opt", "-O2", image[0], "-o", bc], env=c.env)
    run([c.compiler, bc, "-o", exe], env=c.env)
    for program, n, opts in [(image, 1, {}), (image, 3, {}),
                             ((bc, exe), 4, {"LLVOS_PLACEMENT": "3,1,1,3,0"})]:
        out, _, _ = c.launch(program, n, **opts)
        check([x for row in rows(out).values() for _, x in row] == ["f0x3fffffc000000000"], out)
    bad(c, source.replace("phi double", "phi float"), "phi")
    bad(c, source.replace("%grad.field, %grad = reduce.fadd double %r on all", "%grad.field = reduce.fadd double %r"), "undefined value")
    bad(c, source.replace("i64 %nodes", "i64 %rank"), "rank-dependent")
    bad(c, source.replace("fdiv double", "fdiv fast double"), "fast")

    for ty, large, fmt, nan, quiet, sign in [
        ("float", 2**24, "f", "ffa01234", "7fc00000", "80000000"),
        ("double", 2**53, "d", "fff0000000001234", "7ff8000000000000", "8000000000000000"),
    ]:
        def bits(x):
            return "f0x" + struct.pack(">" + fmt, x).hex()

        suffix = "f32" if ty == "float" else "f64"
        source = "llo 1\nsystem @s = ring 5\n" + cancellation(ty, large) + f"""
define {ty} @copy({ty} %v) {{
  ret {ty} %v
}}
define {ty} @scale({ty} %x, {ty} %a) {{
  %y = fmul {ty} %x, %a
  ret {ty} %y
}}
define kernel @copy.each(write {ty} %dst, {ty} %value) {{
  %result = call {ty} @copy({ty} %value)
  store {ty} %result to %dst
  ret void
}}

define kernel @scale.each(read {ty} %src, write {ty} %dst, {ty} %value) {{
  %v0 = load {ty} %src, %index
  %result = call {ty} @scale({ty} %v0, {ty} %value)
  store {ty} %result to %dst
  ret void
}}

define llo @boot() {{
  %job = spawn @terms{ty}(i64 %pid) on all
  %xs = wait %job
  %sum.field, %sum = reduce.fadd {ty} %xs on all
  release %sum.field
  %one = call {ty} @llvm.sqrt.{suffix}({ty} %sum)
  %half = fdiv {ty} %one, 2.0
  %buf = alloc {ty} 7 across all
  %t = launch @copy.each(%buf, %half)
  wait %t
  %many = borrow.window add %buf from 1 count 4 on all
  %single = borrow.window add %buf from 3 count 3 on 4
  window.add {ty} %xs to %many
  release %xs
  window.add {ty} %half to %single
  window.add {ty} 0.0 to %many
  window.add {ty} 0.25 to %single
  close %single
  close %many
  %dst = alloc {ty} 7 across all
  %j = launch @scale.each(%buf, %dst, %half)
  wait %j
"""
        for i in range(7):
            source += f"""  %w{i} = borrow.window read %dst from {i} count 1 on 0
  %v{i} = window.load {ty} %w{i}
  close %w{i}
  print {ty} %v{i}
"""
        source += f"""  %n = fdiv {ty} 0.0, 0.0
  %c = fcmp uno {ty} %n, %n
  %x = select i1 %c, {ty} f0x{nan}, {ty} %n
  %a = spawn @copy({ty} %n) on 0
  wait %a
  %b = spawn @copy({ty} %x) on 0
  wait %b
  %init = launch @init(%buf, -0.0)
  wait %init
  %empty = borrow.window add %buf on all
  close %empty
  %read = borrow.window read %buf on 0
  %zero = reduce.fadd {ty} %read
  close %read
  print {ty} %zero
  release %dst
  release %buf
  ret void
}}"""
        expected = [bits(x) for x in (0.25, 0.75, 0.75, 1.125, 1.125, 0.625, 0.25)]
        expected += ["f0x" + x for x in (quiet, nan, sign)]
        source = source.replace("define llo", f"""define kernel @init(write {ty} %dst, {ty} %v) {{
  store {ty} %v to %dst
  ret void
}}
define llo""")
        image = c.build("add-" + ty, source)
        for n, opts in [(1, {}), (2, {}), (4, {"LLVOS_PLACEMENT": "1,3,0,3,0"})]:
            out, _, capture = c.launch(image, n, **opts)
            check([v for row in rows(out).values() for _, v in row] == expected, out)
        # Swapping two opposite contributions preserves the delivery
        # checksum. Ordered replay must still reject the modified payload.
        changed = False
        for trace in capture.glob("*.llvtrace"):
            original = trace.read_text()
            lines = original.splitlines()
            for i, line in enumerate(lines):
                if not line.startswith("recv ") or line.split()[4] != "2":
                    continue
                data = lines[i+1].split()
                if len(data) < 5 or data[3] == data[4]:
                    continue
                data[3], data[4] = data[4], data[3]
                lines[i+1] = " ".join(data)
                trace.write_text("\n".join(lines) + "\n")
                try:
                    run([c.compiler, "--check-traces", image[0], n, capture, "--lifetime"],
                        env=c.settings(**opts), success=False)
                finally:
                    trace.write_text(original)
                changed = True
                break
            if changed:
                break
        check(changed, "missing multi-leaf packet")
        # A four-leaf tree cancels both pairs. A left fold instead
        # leaves 1. In the next cell, applying handles in close order
        # instead of borrow order loses the unit contribution.
        huge = large * 2
        ordered = f"""llo 1
system @s = ring 5
define llo @boot() {{
  %buf = alloc {ty} 2 across all
  %tree = borrow.window add %buf from 0 count 1 on 3
  %first = borrow.window add %buf from 1 count 1 on 1
  %second = borrow.window add %buf from 1 count 1 on 2
  %third = borrow.window add %buf from 1 count 1 on 4
  window.add {ty} {huge}.0 to %tree
  window.add {ty} 1.0 to %tree
  window.add {ty} -{huge}.0 to %tree
  window.add {ty} 1.0 to %tree
  window.add {ty} 1.0 to %third
  window.add {ty} -{huge}.0 to %second
  window.add {ty} {huge}.0 to %first
  close %third
  close %second
  close %first
  close %tree
  %l = borrow.window read %buf from 0 count 1 on 0
  %x = window.load {ty} %l
  close %l
  print {ty} %x
  %r = borrow.window read %buf from 1 count 1 on 0
  %y = window.load {ty} %r
  close %r
  print {ty} %y
  release %buf
  ret void
}}"""
        image = c.build("ordered-" + ty, ordered)
        for n, opts in [(1, {}), (4, {"LLVOS_PLACEMENT": "1,3,0,3,0"})]:
            out, _, _ = c.launch(image, n, **opts)
            check([v for row in rows(out).values() for _, v in row] == [bits(0), bits(1)], out)
        bad(c, source.replace("window.add " + ty + " %xs", "window.add i64 %xs"), "type mismatch")
        bad(c, source.replace("%half = fdiv", "%half = fadd").replace(
            f"%one = call {ty} @llvm.sqrt.{suffix}({ty} %sum)", f"%one = uitofp i64 %rank to {ty}"), "rank-dependent")
    print("Floating registers, ordered window additions and gradient descent passed", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="llvos-fp-") as tmp:
        campaign = Campaign(Path(tmp), *map(Path, sys.argv[1:3]))
        workers(campaign, sys.argv[3])
        float_helpers(campaign)
        dots(campaign)
        exchange(campaign)
        identity_image(campaign)
        reductions(campaign)
        rounding_order(campaign)
        convergence(campaign)
        region_sums(campaign)
        all_reduce(campaign)
        floating_regions(campaign)
        uniform_registers(campaign)
        print(f"Passed {campaign.count} traced MPI launches and untraced mixed-width exchange")
