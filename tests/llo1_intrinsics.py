"""Exercise the complete checked intrinsic catalog through Lean, LLVM and MPI."""

import json
import math
from pathlib import Path
import struct
import sys
import tempfile

from llo1 import ROOT, invoke
from llo1_runner import Runner


def floating(t, suffix):
    x, y = f"{t} %x", f"{t} -0.5"
    for op in ("sqrt sin cos tan asin acos atan sinh cosh tanh exp exp2 exp10 log log2 log10 "
               "fabs floor ceil trunc round roundeven rint nearbyint canonicalize arithmetic.fence "
               "ssa.copy").split():
        yield op, suffix, t, x
    for op in "atan2 pow copysign minimum maximum minnum maxnum minimumnum maximumnum".split():
        yield op, suffix, t, f"{x}, {y}"
    for op in ("fma", "fmuladd"):
        yield op, suffix, t, f"{x}, {y}, {t} 1.25"
    for op in ("ldexp", "powi"):
        yield op, suffix + ".i32", t, f"{x}, i32 -3"
    for op in ("sincos", "sincospi", "modf"):
        yield op, suffix, (t, t), x
    yield "frexp", suffix + ".i32", (t, "i32"), x
    for op in "lround llround lrint llrint fptosi.sat fptoui.sat".split():
        yield op, "i32." + suffix, "i32", x
    if t == "double":
        yield "fptrunc.round", "f32.f64", "float", x + ', metadata !"round.tonearestaway"'
    yield ("convert.to.arbitrary.fp", "i8." + suffix, "i8",
           x + ', metadata !"Float8E4M3FN", metadata !"round.tonearest", i1 true')
    yield "convert.from.arbitrary.fp", suffix + ".i8", t, 'i8 56, metadata !"Float8E4M3FN"'
    for mask in (1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1023):
        yield "is.fpclass", suffix, "i1", f"{x}, i32 {mask}"


def integers(t):
    x, y = f"{t} %x", f"{t} 3"
    for op in "bitreverse ctpop bswap ssa.copy".split():
        yield op, t, t, x
    for op in "ctlz cttz abs".split():
        yield op, t, t, f"{x}, i1 false"
    for op in "fshl fshr".split():
        yield op, t, t, f"{x}, {y}, {x}"
    for op in ("clmul pdep pext smin smax umin umax sadd.sat uadd.sat ssub.sat usub.sat "
               "sshl.sat ushl.sat expect").split():
        yield op, t, t, f"{x}, {y}"
    yield "expect.with.probability", t, t, f"{x}, {y}, double 0.25"
    for op in ("scmp", "ucmp"):
        yield op, "i8." + t, "i8", f"{x}, {y}"
    for signed in ("s", "u"):
        for op in ("add", "sub", "mul"):
            yield signed + op + ".with.overflow", t, (t, "i1"), f"{x}, {y}"
        for op in ("mul", "div"):
            for sat in ("", ".sat"):
                scale = 2 if (op == "mul") != bool(sat) else 1
                yield signed + op + ".fix" + sat, t, t, f"{x}, {y}, i32 {scale}"


def kernel(t, cases, setup=()):
    """Keep the operands dynamic in both optimization modes."""
    params = [f"&[{t}] %input"]
    names, lines = ["%input"], [f"  %x = load {t} %input, %index", *setup]
    outputs, labels = [], []
    for i, (op, suffix, result, args) in enumerate(cases):
        pair = isinstance(result, tuple)
        ty = "{ " + ", ".join(result) + " }" if pair else result
        lines.append(f"  %r{i} = call {ty} @llvm.{op}.{suffix}({args})")
        for j, item in enumerate(result if pair else [result]):
            value = f"%r{i}"
            if pair:
                lines.append(f"  %v{i}_{j} = extractvalue {ty} {value}, {j}")
                value = f"%v{i}_{j}"
            n = len(outputs)
            if item in ("i1", "i4", "i6"):
                lines.append(f"  %flag{n} = zext {item} {value} to i8")
                item, value = "i8", f"%flag{n}"
            labels.append(f"{op}.{suffix}({args})[{j}]")
            names.append(f"%a{n}")
            params.append(f"&mut [{item}] %a{n}")
            outputs.append(f"{item} {value}")
    formals = ", ".join(params)
    lines = ["llo 1", f"define kernel @evaluate({formals}) {{", *lines, "  ret " + ", ".join(outputs),
             "}", f"define llo @run({formals}) system 5 {{", "  %job = launch @evaluate(" +
             ", ".join(names) + ")", "  wait %job", "  ret void", "}", ""]
    return "\n".join(lines), labels


def differential(t, ty, cases, inputs, setup=()):
    source, labels = kernel(ty, cases, setup)
    t.compile(source, "all-" + ty)
    args = ["--llvos-arg=input=[" + ",".join(inputs) + "]"]
    zeros = ",".join(["0"] * len(inputs))
    args += [f"--llvos-arg=a{i}=[{zeros}]" for i in range(len(labels))]
    ref = invoke(t.cli, "--run-ref", t.file, 3, "--dump-arrays", *args).splitlines()
    assert len(ref) == len(labels)
    ir = invoke(t.cli, "--emit-llvm", t.file, 3, 0, *args)
    invoke(t.llvm / "opt", "-passes=verify,default<O2>,verify", "-disable-output", "-", stdin=ir)
    trace = Path(tempfile.mkdtemp(dir=t.work)) / (ty + ".trace")
    for level, action in (("-O0", "trace"), ("-O2", "replay")):
        actual = invoke(t.mpi, "-n", 3, t.runner, t.image, level, "--dump-arrays", *args,
                        f"--{action}={trace}", placement="2,0,1,2,0").splitlines()
        assert len(actual) == len(ref)
        for label, a, b in zip(labels, ref, actual):
            if a != b:
                diff = [(x, u, v) for x, u, v in zip(inputs, array(a), array(b)) if u != v]
                raise AssertionError((ty, level, label, diff[:5] or (a, b)))
    return [array(row) for row in ref]


def array(row):
    return row.split("=[")[1][:-1].split(",")


def catalog(t):
    operations = set()
    for ty, suffix, payload, negzero in [
            ("float", "f32", "f0xff800042", "f0x80000000"),
            ("double", "f64", "f0xfff0000000000042", "f0x8000000000000000")]:
        cases = list(floating(ty, suffix))
        operations.update(op for op, *_ in cases)
        values = ["0", "-0", "0.5", "-0.5", "0.75", "-2.5", "2.5", "inf", "-inf", payload, "qnan"]
        rows = differential(t, ty, cases, values)
        zero = "f0x" + "0" * (len(negzero) - 3)
        assert rows[1][:2] == [zero, negzero]  # sin(+0), sin(-0)
        assert rows[-12][9:] == ["1", "0"]  # signaling NaN only
        assert rows[-11][9:] == ["0", "1"]  # quiet NaN only
    for ty in ("i16", "i64"):
        cases = list(integers(ty))
        operations.update(op for op, *_ in cases)
        width = int(ty[1:])
        values = ["0", "1", "3", "-1", "-7", "1234", str(1 << (width-1)), str((1 << (width-1))-1)]
        rows = differential(t, ty, cases, values)
        assert rows[0][1] == str(1 << (width-1)) and rows[1][3] == str(width)
    # New catalog entries must have a reference/JIT case.
    names = (t.tools.parent / "generated/LLO1Intrinsics.inc").read_text().splitlines()[1:]
    assert operations == {json.loads(s.rstrip(","))[5:] for s in names}
    reference = (ROOT / "docs/llo1-intrinsics.md").read_text()
    assert all(f"`{op}`" in reference for op in operations)


def rejected(t):
    def source(body):
        return ("llo 1\ndefine llo @bad(i8 %x, i1 %flag, i32 %scale) system %size {\n  "
                + body + "\n  ret void\n}\n")

    for call, message in [
        ("double @llvm.sin.f64(float 0.0)", "wrong signature"),
        ("float @llvm.cos.f64(double 0.0)", "Use call double @llvm.cos.f64(double 0.0)"),
        ("double @llvm.sin.f64()", "wrong signature"),
        ("double @llvm.sin.i8(i8 %x)", "invalid intrinsic overload"),
        ("i8 @llvm.not.an.intrinsic.i8(i8 %x)", "unsupported intrinsic"),
        ("i64 @llvm.readcyclecounter()", "unsupported intrinsic"),
        ("i8 @llvm.bswap.i8(i8 %x)", "invalid intrinsic overload"),
        ("i1 @llvm.ucmp.i1.i8(i8 %x, i8 3)", "invalid intrinsic overload"),
        ("i8 @llvm.ctlz.i8(i8 %x, i1 %flag)", "must be an immediate"),
        ("i8 @llvm.cttz.i8(i8 0, i1 true)", "invalid intrinsic operand"),
        ("i8 @llvm.abs.i8(i8 -128, i1 true)", "invalid intrinsic operand"),
        ("i8 @llvm.ushl.sat.i8(i8 %x, i8 8)", "invalid shift count"),
        ("i8 @llvm.sdiv.fix.i8(i8 %x, i8 0, i32 1)", "invalid integer division"),
        ("i8 @llvm.smul.fix.i8(i8 -128, i8 -1, i32 0)", "invalid intrinsic operand"),
        ("i8 @llvm.umul.fix.sat.i8(i8 %x, i8 1, i32 %scale)", "must be an immediate"),
        ("i8 @llvm.smul.fix.i8(i8 %x, i8 1, i32 8)", "invalid fixed-point scale"),
        ("i8 @llvm.udiv.fix.i8(i8 %x, i8 1, i32 9)", "invalid fixed-point scale"),
        ("i1 @llvm.is.fpclass.f32(float 1.0, i32 1024)", "invalid floating-point class mask"),
        ("i1 @llvm.is.fpclass.f32(float 1.0, i32 %scale)", "must be an immediate"),
        ("i1 @llvm.is.fpclass.f32(float 1.0, /* ignored */ i32 1)", "expected a typed scalar"),
        ('float @llvm.fptrunc.round.f32.f64(double 1.0, metadata !"round.dynamic")', "rounding mode"),
        ('double @llvm.fptrunc.round.f32.f64(double 1.0, metadata !"round.upward")',
         'Use call float @llvm.fptrunc.round.f32.f64(double 1.0, metadata !"round.upward")'),
        ('float @llvm.fptrunc.round.f32.f64(double 1.0, metadata !1)', "literal conversion metadata"),
        ('float @llvm.convert.from.arbitrary.fp.f32.i8(i8 %x, metadata !"Float6E3M2FN")', "requires an i6"),
        ('float @llvm.convert.from.arbitrary.fp.f32.i8(i8 %x, metadata !"Bogus")', "unsupported floating-point"),
        ('i8 @llvm.convert.to.arbitrary.fp.i8.f64(double 3.0, metadata !"Float8E4M3", '
         'metadata !"round.tonearest", i1 %flag)', "argument 4"),
        ('i4 @llvm.convert.to.arbitrary.fp.i4.f64(double qnan, metadata !"Float4E2M1FN", '
         'metadata !"round.tonearest", i1 true)', "invalid intrinsic operand"),
        ("i8 @llvm.expect.with.probability.i8(i8 %x, i8 0, double qnan)", "probability"),
        ("i8 @llvm.expect.with.probability.i8(i8 %x, i8 0, double 1.5)", "probability"),
        ("{ i8, i8 } @llvm.sadd.with.overflow.i8(i8 %x, i8 1)", "wrong signature"),
    ]:
        t.reject(source("%r = call " + call), message)
    pair = "%p = call { i8, i1 } @llvm.uadd.with.overflow.i8(i8 %x, i8 1)"
    project = "%v = extractvalue { i8, i1 } %p, 0"
    for body, message in [
        (pair + "\n  " + project[:-1] + "2", "exceeds 1"),
        (pair + "\n  " + project.replace("i8", "i16"), "incorrect result pair type"),
        (pair + "\n  " + project.replace("%v", "%p"), "duplicate SSA name"),
        (pair + "\n  %v = add i8 %p, %x", "undefined value"),
        (project + "\n  " + pair, "dominance"),
    ]:
        t.reject(source(body), message)
    t.compile(source(pair + "\n  " + project))
    # An Image contains untrusted source tokens, including overload names.
    altered = t.image.read_bytes().replace(b"overflow.i8", b"overflow.i9")
    assert altered != t.image.read_bytes()
    t.image.write_bytes(altered)
    invoke(t.cli, "--check-image", t.image, error="wrong signature")


FAULTS = """llo 1
define kernel @try(&mut [i8] %a) {
  %x = load i8 %a, %index
  %y = call i8 OP
  ret i8 %y
}
define kernel @ok(&mut [i8] %b) {
  ret i8 42
}
define llo @run(&mut [i8] %a, &mut [i8] %b) system %size {
  %bad = launch @try(%a)
  %good = launch @ok(%b)
  wait %good
  wait %bad
  ret void
}
"""


def faults(t):
    for op, x, message in [
        ("@llvm.ctlz.i8(i8 %x, i1 true)", 0, "invalid intrinsic operand"),
        ("@llvm.abs.i8(i8 %x, i1 true)", 128, "invalid intrinsic operand"),
        ("@llvm.sshl.sat.i8(i8 1, i8 %x)", 8, "invalid shift count"),
        ("@llvm.sdiv.fix.sat.i8(i8 4, i8 %x, i32 0)", 0, "invalid integer division"),
        ("@llvm.umul.fix.i8(i8 %x, i8 3, i32 0)", 100, "invalid intrinsic operand"),
    ]:
        t.compile(FAULTS.replace("OP", op))
        a = f"a=[2,3,{x},4]"
        t.compare(a + "\nb=[42]", [a, "b=[0]"], placement="2,0,1",
                  error="failed at wait: output index 2: " + message)
    t.compile(FAULTS.replace("  %y = call i8 OP", """  %d = uitofp i8 %x to double
  %wide = fmul double %d, 10.0
  %y = call i8 @llvm.convert.to.arbitrary.fp.i8.f64(double %wide, metadata !"Float8E4M3FN", metadata !"round.tonearest", i1 false)"""))
    t.compare("a=[2,3,100,4]\nb=[42]", ["a=[2,3,100,4]", "b=[0]"],
              error="failed at wait: output index 2: invalid intrinsic operand")


def libraries(t):
    """Round trip each base name through LLVM's printer and bitcode reader."""
    declarations = {}
    functions = []
    for ty, cases in [("double", floating("double", "f64")), ("i16", integers("i16"))]:
        lines = [f"define {ty} @all_{ty}({ty} %x) {{"]
        for i, (op, suffix, result, args) in enumerate(cases):
            name = "@llvm." + op + "." + suffix
            rt = "{ " + ", ".join(result) + " }" if isinstance(result, tuple) else result
            types = ", ".join(a.split()[0] for a in args.split(", "))
            declarations[name] = f"declare {rt} {name}({types})"
            lines.append(f"  %r{i} = call {rt} {name}({args})")
            if op == "sincos":
                lines.append(f"  %result = extractvalue {rt} %r{i}, 1")
            if op == "ctpop":
                lines.append(f"  %result = add i16 %r{i}, 0")
        functions.extend([*lines, f"  ret {ty} %result", "}"])
    ll = t.work / "intrinsics.ll"
    bc = ll.with_suffix(".bc")
    ll.write_text("\n".join([*declarations.values(), *functions]) + """
define i1 @payload() {
  %yes = call i1 @llvm.is.fpclass.f64(double f0xfff0000000000042, i32 1)
  ret i1 %yes
}
""")
    invoke(t.llvm / "llvm-as", ll, "-o", bc)
    src = """llo 1
define llo @main() system %size {
  %cos = call double @all_double(double 0.0)
  %bits = call i16 @all_i16(i16 3)
  %snan = call i1 @payload()
  ret double %cos, i16 %bits, i1 %snan
}
"""
    images = []
    for lib in (ll, bc):
        t.compile(src, "linked", [f"--link-llvm={lib}"])
        images.append(t.image.read_bytes())
        t.compare("f0x3ff0000000000000 2 1", n=2)
    assert images[0] == images[1] and b"/*" not in images[0]
    for declaration in ("i64 @llvm.readcyclecounter()", "<2 x float> @llvm.sin.v2f32(<2 x float>)"):
        ll.write_text("declare " + declaration + "\n")
        invoke(t.cli, "--check", t.file, f"--link-llvm={ll}", error="unsupported intrinsic")


def wave(t):
    t.compile((ROOT / "examples/llo1-waves.llo").read_text(), "waves")
    args = ["width=3", "offset=1", "wavelength=8"]
    args.extend(name + "=[0,0,0]" for name in ("plusC", "plusS", "minusC", "minusS"))
    ref = invoke(t.cli, "--run-ref", t.file, 3, "--dump-arrays", *("--llvos-arg=" + a for a in args))
    t.compare(ref, args, placement="0,1,2,0,1,2,0")
    for line, sign, trig in zip(ref.splitlines(), (1, 1, -1, -1), (math.cos, math.sin) * 2):
        def point(x):
            r = math.sqrt(x*x + 100)
            return trig(math.pi * r / 4) * (10 / r)
        for i, bits in enumerate(line.split("=[")[1][:-1].split(",")):
            got, = struct.unpack(">d", bytes.fromhex(bits[3:]))
            assert math.isclose(got, point(i) + sign*point(2-i), abs_tol=1e-14)


FORMATS = [
    # Encoded width, fraction bits, exponent bias, greatest positive finite code.
    ("Float8E5M2", 8, 2, 15, 123), ("Float8E5M2FNUZ", 8, 2, 16, 127),
    ("Float8E4M3", 8, 3, 7, 119), ("Float8E4M3FN", 8, 3, 7, 126),
    ("Float8E4M3FNUZ", 8, 3, 8, 127), ("Float8E4M3B11FNUZ", 8, 3, 11, 127),
    ("Float8E3M4", 8, 4, 3, 111), ("Float8E8M0FNU", 8, 0, 127, 254),
    ("Float6E3M2FN", 6, 2, 3, 31), ("Float6E2M3FN", 6, 3, 1, 31),
    ("Float4E2M1FN", 4, 1, 1, 7),
]
MODES = ("tonearest", "tonearestaway", "towardzero", "upward", "downward")


def bits(value, ty="double"):
    return "f0x" + struct.pack(">d" if ty == "double" else ">f", value).hex()


def decode(code, spec):
    name, width, fraction, bias, last = spec
    code %= 1 << width
    if name == "Float8E8M0FNU":
        return math.ldexp(1.0, code-bias) if code <= last else math.nan
    sign = -1.0 if code >> (width-1) else 1.0
    if name.endswith("FNUZ") and code == 128:
        return math.nan
    mag = code % (1 << (width-1))
    if mag > last:
        return sign * math.inf if mag == last+1 and not name.endswith("FN") else math.nan
    e, frac = divmod(mag, 1 << fraction)
    return sign * math.ldexp(bool(e) + frac / (1 << fraction), max(e, 1)-bias)


def formats(t):
    cases = []
    setup = ["  %x4 = trunc i8 %x to i4", "  %x6 = trunc i8 %x to i6"]
    for name, w, *_ in FORMATS:
        x = "%x" if w == 8 else f"%x{w}"
        for ty, suffix in (("double", "f64"), ("float", "f32")):
            cases.append(("convert.from.arbitrary.fp", f"{suffix}.i{w}", ty, f'i{w} {x}, metadata !"{name}"'))
    rows = differential(t, "i8", cases, list(map(str, range(256))), setup)
    for i, (_, _, ty, _) in enumerate(cases):
        spec = FORMATS[i // 2]
        assert rows[i] == [bits(decode(x, spec), ty) for x in range(256)], spec

    # Around 1, the nearest representable numbers are separated by 2^-fraction.
    inputs = [0.0, -0.0, 1.0, -1.0, 1e300, -1e300]
    for spec in FORMATS:
        _, _, fraction, bias, _ = spec
        for mid in (1 + 2**(-fraction-1), 2**(-bias-fraction)):
            inputs.extend([math.nextafter(mid, 0), mid, math.nextafter(mid, math.inf), -mid])
    cases = [("convert.to.arbitrary.fp", f"i{w}.f64", f"i{w}",
              f'double %x, metadata !"{name}", metadata !"round.{mode}", i1 true')
             for name, w, *_ in FORMATS for mode in MODES]
    rows = differential(t, "double", cases, list(map(bits, inputs)))
    for i, (name, w, fraction, bias, last) in enumerate(FORMATS):
        one = bias << fraction
        unsigned = name == "Float8E8M0FNU"
        neg = 0 if unsigned else (1 << (w-1)) + last
        for j, mode in enumerate(MODES):
            row = list(map(int, rows[i*len(MODES)+j]))
            assert row[2] == one and row[4:6] == [last, neg], (name, mode, row[:6])
            start = 6+8*i
            tie = mode in ("upward", "tonearestaway") or (mode == "tonearest" and unsigned)
            expected = [one + (mode == "upward"), one + tie, one + (tie or mode == "tonearest")]
            assert row[start:start+3] == expected, (name, mode, row[start:start+3])

    cases = [("fptrunc.round", "f32.f64", "float", f'double %x, metadata !"round.{m}"') for m in MODES]
    values = [1+2**-24, -1-2**-24, 2**-150, -(2**-150), 2.0**128, -2.0**128, math.inf, math.nan]
    rows = differential(t, "double", cases, list(map(bits, values)))
    for mode, row in zip(MODES, rows):
        pos = mode in ("upward", "tonearestaway")
        neg = mode in ("downward", "tonearestaway")
        assert row[:4] == [bits(v, "float") for v in (1+pos*2**-23, -1-neg*2**-23,
                                                       pos*2**-149, -(neg*2**-149))]
        assert row[4] == ("f0x7f7fffff" if mode in ("towardzero", "downward") else "f0x7f800000")
        assert row[5] == ("f0xff7fffff" if mode in ("towardzero", "upward") else "f0xff800000")
        assert row[6:] == ["f0x7f800000", "f0x7fc00000"]


def precision(t):
    # The JIT knows entry inputs at specialization time. LLVM's folder
    # has rounded atan(float(0.4)) differently from the scalar libcall.
    t.compile("""llo 1
define llo @fold(float %x) system %size {
  %a = call float @llvm.atan.f32(float %x)
  %s = call double @llvm.sin.f64(double 0.75)
  %c = call double @llvm.cos.f64(double 0.75)
  ret float %a, double %s, double %c
}
""")
    ref = invoke(t.cli, "--run-ref", t.file, 2, "--llvos-arg=x=0.4")
    t.compare(ref, ["x=0.4"], n=2)
    # Only arithmetic NaNs are canonical. Observers must see the correct
    # sign, payload and signaling class through a helper, phi and select.
    t.compile("""llo 1
define double @choose(double %x, i1 %raw) {
entry:
  br i1 %raw, label %keep, label %math
keep:
  br label %join
math:
  %root = call double @llvm.sqrt.f64(double %x)
  br label %join
join:
  %p = phi double [ %x, %keep ], [ %root, %math ]
  %s = select i1 %raw, double %x, double %p
  ret double %s
}
define kernel @inspect(&[double] %src, &mut [double] %mag, &mut [double] %sign, &mut [i8] %snan) {
  %x = load double %src, %index
  %raw = icmp eq i64 %index, 0
  %y = call double @choose(double %x, i1 %raw)
  %m = call double @llvm.fabs.f64(double %y)
  %s = call double @llvm.copysign.f64(double 1.0, double %y)
  %q = call i1 @llvm.is.fpclass.f64(double %y, i32 1)
  %b = zext i1 %q to i8
  ret double %m, double %s, i8 %b
}
define llo @run(&[double] %src, &mut [double] %mag, &mut [double] %sign, &mut [i8] %snan) system %size {
  %job = launch @inspect(%src, %mag, %sign, %snan)
  wait %job
  ret void
}
""")
    snan = "f0xfff0000000000042"
    t.compare("mag=[f0x7ff0000000000042,f0x7ff8000000000000,f0x7ff8000000000000]\n"
              "sign=[f0xbff0000000000000,f0x3ff0000000000000,f0x3ff0000000000000]\nsnan=[1,0,0]",
              [f"src=[{snan},{snan},-4]", "mag=[0,0,0]", "sign=[0,0,0]", "snan=[0,0,0]"])
    # Ensure the integer exponent survives both narrowing and widening.
    # Use a fused example which rounds to zero if multiplication is split.
    t.compile("""llo 1
define llo @run(double %x, i64 %e) system %size {
  %v = call double @llvm.powi.f64.i64(double %x, i64 %e)
  %a = call double @llvm.ldexp.f64.i64(double %x, i64 %e)
  %pair = call { double, i16 } @llvm.frexp.f64.i16(double %x)
  %f = extractvalue { double, i16 } %pair, 0
  %n = extractvalue { double, i16 } %pair, 1
  %d = call double @llvm.fma.f64(double f0x3ff0000000000001, double f0x3feffffffffffffe, double -1.0)
  %s = call float @llvm.fmuladd.f32(float f0x3f800001, float f0x3f7ffffe, float -1.0)
  ret double %v, double %a, double %f, i16 %n, double %d, float %s
}
""")
    fused = f"{bits(-(2**-104))} {bits(-(2**-46), 'float')}"
    t.compare(f"{bits(0.125)} {bits(0.25)} {bits(0.5)} 2 {fused}", ["x=2", "e=-3"])
    t.compare(f"{bits(1)} {bits(-0.0)} {bits(-0.5)} 1 {fused}", ["x=-1", "e=-9223372036854775808"])


def outlined_pair(t):
    # Leave both results live across an entry partition. Neither use may
    # be mistaken for a handle or lost when the second part is outlined.
    src = """llo 1
define llo @run(i64 %x) system %size {
  %p = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %x, i64 1)
"""
    src += "".join(f"  %p{i} = call i64 @llvm.ctpop.i64(i64 %x)\n" for i in range(255))
    src += """  %y = extractvalue { i64, i1 } %p, 0
  %b = extractvalue { i64, i1 } %p, 1
  ret i64 %y, i1 %b, i64 %p254
}
"""
    t.compile(src)
    t.compare("0 1 64", ["x=-1"])
    logical = invoke(t.cli, "--emit-llo-ir", t.file)
    assert logical.count("declare i64 @llvm.ctpop.i64") == 1
    assert "declare { i64, i1 } @llvm.uadd.with.overflow.i64" in logical


def widths(t):
    t.compile("""llo 1
define llo @widths(i13 %x, i48 %bytes) system 1 {
  %wide = call i48 @llvm.bswap.i48(i48 %bytes)
  %r = call i13 @llvm.fshl.i13(i13 %x, i13 %x, i13 28)
  %s = call i13 @llvm.fshr.i13(i13 %x, i13 %x, i13 27)
  %u = call i13 @llvm.umul.fix.i13(i13 %x, i13 8191, i32 13)
  %v = call i13 @llvm.smul.fix.i13(i13 %x, i13 -3, i32 1)
  %i = call i2 @llvm.scmp.i2.i13(i13 %x, i13 2)
  %c = call i1 @llvm.cttz.i1(i1 false, i1 false)
  ret i48 %wide, i13 %r, i13 %s, i13 %u, i13 %v, i2 %i, i1 %c
}
""")
    t.compare(f"{0x060504030201} 4 4096 0 8191 3 1", ["x=1", f"bytes={0x010203040506}"], n=1)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        runner = Runner(sys.argv, work)
        catalog(runner)
        widths(runner)
        outlined_pair(runner)
        precision(runner)
        formats(runner)
        libraries(runner)
        wave(runner)
        rejected(runner)
        faults(runner)
    print("Checked LLVM intrinsics passed")
