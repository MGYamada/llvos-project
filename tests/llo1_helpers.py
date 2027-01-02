"""Mergeable LLVM interfaces, Clang's scalar subset and multi-argument launches."""
import json
import struct
import sys
import tempfile

from llo1 import ROOT, invoke
from llo1_runner import Runner
from support import run


PAIR = """llo 1
define llo @run() system %size {
  %x = call i64 @twice(i64 2)
  %y = call i64 @thrice(i64 %x)
  ret i64 %y
}
"""


def link(t):
    a, b = t.work / "first.ll", t.work / "second.ll"
    twice = "define i64 @twice(i64 %x) { %v = shl i64 %x, 1\n ret i64 %v }\n"
    thrice = "define i64 @thrice(i64 %x) { %v = mul i64 %x, 3\n ret i64 %v }\n"
    helper = "i64 @shared(i64 %x) { ret i64 %x }\n"
    source = t.work / "pair.llo"
    source.write_text(PAIR)
    image = t.work / "pair.image"

    def emit(*libs):
        invoke(t.tools / "llvos-link", source, *libs, "-o", image)
        return image.read_bytes()

    a.write_text(twice + thrice)
    expected = emit(a)
    assert invoke(t.mpi, "-n", 2, t.runner, image) == "12"
    pairs = [(f"define {k} " + helper, f"define {k} " + helper)
             for k in ("linkonce", "linkonce_odr", "weak", "weak_odr")]
    pairs += [("define available_externally " + helper, "define " + helper),
              ("define weak " + helper, "define " + helper),
              ("%struct.S = type {i64, i64}\n@g = external global %struct.S\n",
               "%struct.S = type {i64, i64}\n@g = global %struct.S zeroinitializer\n")]
    for left, right in pairs:
        a.write_text(twice + left)
        b.write_text(thrice + right)
        assert emit(a, b) == emit(b, a) == expected
    for linkage in ["linkonce", "linkonce_odr"]:
        a.write_text(twice.replace("define ", "define " + linkage + " "))
        b.write_text(thrice)
        assert emit(a, b) == emit(b, a) == expected
    for left, right, error in [
        ("define " + helper, "define " + helper, "duplicate definition @shared"),
        ("declare i32 @shared(i32)", "define weak " + helper, "type mismatch for @shared"),
        ("@g = external global i32", "@g = global i64 1", "type mismatch for @g"),
    ]:
        a.write_text(twice + left)
        b.write_text(thrice + right)
        _, err = run([t.tools / "llvos-link", source, a, b, "-o", image], success=False)
        assert error in err and str(a) in err and str(b) in err, err
        assert image.read_bytes() == expected
    a.write_text("@g = global i64 1\ndefine i64 @twice(i64 %x) { %v = load i64, ptr @g\n ret i64 %v }")
    invoke(t.cli, "--check", source, f"--link-llvm={a}", error="unsupported global data @g")


MIXED = """llo 1
define double @mul(double %x, double %y) {
  %p = fmul double %x, %y
  ret double %p
}
define double @root(double %x, double %y) {
  %s = call double @mul(double %x, double %y)
  %r = call double @llvm.sqrt.f64(double %s)
  ret double %r
}
define kernel @scale(&mut [double] %out, i64 %n, float %a, double %b, i32 %c) {
  %i = uitofp i64 %index to double
  %a64 = fpext float %a to double
  %v = call double @mul(double %i, double %a64)
  %c64 = uitofp i32 %c to double
  %r = call double @root(double %b, double %c64)
  %first = icmp ult i64 %index, %n
  %answer = select i1 %first, double %r, double %v
  ret double %answer
}
define llo @run(&mut [double] %out, i64 %n, float %a, double %b, i32 %c) system %size {
  %t = launch @scale(%out, %n, %a, %b, %c)
  wait %t
  ret void
}
"""


def calls(t):
    t.compile((ROOT / "examples/llo1-scale.llo").read_text(), "scale")
    t.compare("out=[" + "f0x0000000000000000," * 4 + "f0x3fd0000000000000]", ["out=[9,8,7,6,5]"])
    args = ["out=[0,0,0,0]", "n=1", "a=2.0", "b=3.0", "c=3"]
    expected = "out=[" + ",".join("f0x" + struct.pack(">d", x).hex() for x in [3, 2, 4, 6]) + "]"
    t.compile(MIXED)
    t.compare(expected, args)
    helper, body = MIXED.removeprefix("llo 1\n").split("define double @root")
    lib = t.work / "mul.ll"
    lib.write_text(helper)
    t.compile("llo 1\ndefine double @root" + body, "external-mul", [f"--link-llvm={lib}"])
    t.compare(expected, args)
    inline = MIXED.replace("call double @mul(double %i, double %a64)", "fmul double %i, %a64")
    t.compile(inline.replace("launch @scale(%out, %n, %a, %b, %c)", "launch @scale(%out, %n, 2.0, %b, 3)"))
    t.compare(expected, args)
    for i in range(4):
        values = ["%n", "%a", "%b", "%c"]
        values[i] = "%rank"
        t.reject(MIXED.replace("launch @scale(%out, %n, %a, %b, %c)",
                               "launch @scale(%out, " + ", ".join(values) + ")"), "%rank")
    t.reject(MIXED.replace("fmul double %x, %y", "call double @mul(double %x, double %y)"),
             "recursive calculation function @mul")
    t.reject(MIXED.replace("call double @mul", "call double @missing"), "unresolved double function @missing")


COLLATZ = """unsigned long collatz(unsigned long n) {
    unsigned long steps = 0;
    while (n > 1) {
        n = (n & 1) ? 3 * n + 1 : n >> 1;
        steps++;
    }
    return steps;
}
"""

# Keep the import checks mandatory on installations that ship LLVM without
# Clang. Exercise the actual front end too when it accompanies llvm-config.
LOOP = """define dso_local i64 @collatz(i64 noundef %0) #0 {
  %2 = alloca i64, align 8
  %3 = alloca i64, align 8
  store i64 %0, ptr %2, align 8
  store i64 0, ptr %3, align 8
  br label %4
4:
  %5 = load i64, ptr %2, align 8
  %6 = icmp ugt i64 %5, 1
  br i1 %6, label %7, label %16
7:
  %8 = and i64 %5, 1
  %9 = icmp eq i64 %8, 0
  %10 = mul i64 %5, 3
  %11 = add i64 %10, 1
  %12 = lshr i64 %5, 1
  %13 = select i1 %9, i64 %12, i64 %11
  store i64 %13, ptr %2, align 8
  %14 = load i64, ptr %3, align 8
  %15 = add i64 %14, 1
  store i64 %15, ptr %3, align 8
  br label %4, !llvm.loop !0
16:
  %17 = load i64, ptr %3, align 8
  ret i64 %17
}
attributes #0 = { noinline nounwind optnone uwtable "min-legal-vector-width"="128" "target-cpu"="x86-64" }
!0 = distinct !{!0}
"""


def clang_helpers(t):
    src = (ROOT / "examples/llo1-step.llo").read_text().replace(
        "add i64 %index, 1", "call i64 @collatz(i64 %index)")
    lib = t.work / "collatz.ll"
    option = f"--link-llvm={lib}"
    lib.write_text(LOOP)
    t.compile(src, "collatz", [option])
    t.compare("7")
    for flag, op in [("exact", "lshr"), ("nsw", "add"), ("nuw", "mul")]:
        lib.write_text(LOOP.replace(op + " i64", f"{op} {flag} i64"))
        diag, = json.loads(invoke(t.cli, "--check", t.file, option, "--json", error=flag))["diagnostics"]
        assert f"'{flag}' on {op}" in diag["message"] and "clang -O0 -fwrapv" in diag["suggestion"]
    for attr in ['"min-legal-vector-width"="3x"', '"unsafe-fp-math"="true"', '"unrecognized"']:
        lib.write_text(LOOP.replace('"min-legal-vector-width"="128"', attr))
        invoke(t.cli, "--check", t.file, option, error="unsupported attribute")
    clang = t.llvm / "clang"
    if not clang.exists():
        return
    for target in ("x86_64-unknown-linux-gnu", "arm64-apple-macosx"):
        cmd = [clang, "-target", target, "-S", "-emit-llvm"]
        invoke(*cmd, "-O0", "-fwrapv", "-x", "c", "-", "-o", lib, stdin=COLLATZ)
        t.compile(src, "collatz", [option])
        t.compare("7")
        invoke(*cmd, "-O2", "-x", "c", "-", "-o", lib, stdin=COLLATZ)
        if "lshr exact" in lib.read_text():
            invoke(t.cli, "--check", t.file, option, error="flag 'exact' on lshr")
        else:
            assert invoke(t.cli, "--run-ref", t.file, 3, option) == "7"
        libs = []
        for name, op in [("twice", "<< 1"), ("thrice", "* 3")]:
            cpp = f"""inline long clampTo(long x, long hi) {{ return x < hi ? x : hi; }}
extern "C" unsigned long {name}(unsigned long x) {{ return x {op}; }}
long limit_{name}(long x) {{ return clampTo(x, 10); }}
"""
            path = t.work / f"{name}.ll"
            invoke(*cmd, "-O0", "-x", "c++", "-", "-o", path, stdin=cpp)
            libs.append(f"--link-llvm={path}")
        t.compile(PAIR, "cpp", libs)
        t.compare("12")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        runner = Runner(sys.argv, work)
        link(runner)
        calls(runner)
        clang_helpers(runner)
    print("LLVM linkage, scalar calls and Clang loop import passed")
