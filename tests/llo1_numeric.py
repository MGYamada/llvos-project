"""Bit-level differential checks for scalar LLVM and lane budgets."""
import sys
import tempfile

from llo1 import ROOT, invoke
from llo1_runner import Runner

COLUMN = """llo 1
define i64 @column(i64 %i, i64 %cols) {
  %result = urem i64 %i, %cols
  ret i64 %result
}
define kernel @calculate(&mut [i64] %dst, i64 %cols) {
  %result = call i64 @column(i64 7, i64 %cols)
  ret i64 %result
}
define llo @run(&mut [i64] %result, i64 %cols) system %size {
  %t = launch @calculate(%result, %cols)
  wait %t
  ret void
}
"""

LOOP = """llo 1
define kernel @loop(&mut [i64] %dst, i64 %n) {
entry:
  br label %body
body:
  %i = phi i64 [ 0, %entry ], [ %next, %body ]
  %next = add i64 %i, 1
  %more = icmp ult i64 %next, %n
  br i1 %more, label %body, label %done
done:
  ret i64 %next
}
define llo @run(&mut [i64] %result, i64 %n) system %size {
  %t = launch @loop(%result, %n)
  wait %t
  ret void
}
"""

FLOAT = """llo 1
define float @keep(float %v) {
  ret float %v
}
define kernel @classify(&[float] %src, &mut [float] %copy, &mut [float] %math, &mut [double] %cast) {
entry:
  %v = load float %src, %index
  %nan = fcmp uno float %v, %v
  br i1 %nan, label %yes, label %no
yes:
  %payload = call float @keep(float %v)
  br label %return
no:
  br label %return
return:
  %p = phi float [ %payload, %yes ], [ %v, %no ]
  %chosen = select i1 %nan, float %p, float %v
  %sqrt = call float @llvm.sqrt.f32(float %p)
  %large = fpext float %v to double
  ret float %chosen, float %sqrt, double %large
}
define llo @run(&[float] %src, &mut [float] %copy, &mut [float] %math, &mut [double] %cast) system 2 {
  %t = launch @classify(%src, %copy, %math, %cast)
  wait %t
  ret void
}
"""

NARROW = """llo 1
define kernel @increment(&mut [i16] %x) {
  %old = load i16 %x, %index
  %n = add i16 %old, 1
  ret i16 %n
}
define llo @run(&mut [i16] %x) system 1 {
  %t = launch @increment(%x)
  wait %t
  ret void
}
"""


def test(t):
    parts = (ROOT / "examples/llo1-parts.llo").read_text()
    t.compile(parts)
    t.compare("q=[4294967294,2,0]\nr=[4294967295,1,0]\n"
              "v=[f0xc01c000000000000,f0x401c000000000000,f0x0000000000000000]",
              ["x=[-7,7,0]", "d=3", "q=[0,0,0]", "r=[0,0,0]", "v=[0,0,0]"])
    for d, index in [(0, 0), (-1, 1)]:
        t.compare("q=[8,9]\nr=[7,6]\nv=[f0x8000000000000000,f0x7ff0000000000042]",
                  ["x=[-7,-2147483648]", f"d={d}", "q=[8,9]", "r=[7,6]", "v=[-0,f0x7ff0000000000042]"],
                  error=f"failed at wait: output index {index}: invalid integer division")
    t.compare("q=[]\nr=[]\nv=[]", ["x=[]", "d=0", "q=[]", "r=[]", "v=[]"])
    t.compare("q=[]\nr=[0]\nv=[]", ["x=[]", "d=1", "q=[]", "r=[0]", "v=[]"],
              error="launch output length mismatch")
    for op in ["sdiv", "srem"]:
        t.reject(parts.replace("sdiv i32 %a, %d", f"{op} i32 -2147483648, -1"), "invalid integer division")
    t.reject(parts.replace("sdiv i32 %a, %d", "udiv i32 %a, 0"), "invalid integer division")
    t.reject(parts.replace("ret i32 %quotient, i32 %remainder, double %value",
                           "ret double %value, i32 %quotient, i32 %remainder"), "expected ret")
    t.reject(parts.replace("sdiv i32 %a, %d", "shl i32 %a, 32"), "invalid shift count")
    t.reject(parts.replace("[i32]", "[i13]"), "array elements")
    t.reject(parts.replace("sdiv i32 %a, %d", "sdiv exact i32 %a, %d"), "unsupported scalar operation")

    t.compile(NARROW)
    t.compare("x=[0,256,32769]", ["x=[65535,255,32768]"], placement="2")
    invoke(t.mpi, "-n", 2, t.tools / "llo1-wire-test", t.image)
    for bits in [8, 32, 64]:
        t.compile(NARROW.replace("i16", f"i{bits}"))
        t.compare("x=[0,1,129]", [f"x=[{(1 << bits)-1},0,128]"], placement="1", levels=("-O2",))

    t.compile(FLOAT)
    t.compare("copy=[f0xff800001,f0x80000000,f0x40800000]\n"
              "math=[f0x7fc00000,f0x80000000,f0x40000000]\n"
              "cast=[f0x7ff8000000000000,f0x8000000000000000,f0x4010000000000000]",
              ["src=[f0xff800001,-0.0,4]", "copy=[0,0,0]", "math=[0,0,0]", "cast=[0,0,0]"],
              placement="2,0")
    t.compile("""llo 1
define llo @run(i64 %x, i8 %b, i13 %s) system 1 {
  %direct = sitofp i64 %x to float
  %asDouble = sitofp i64 %x to double
  %twice = fptrunc double %asDouble to float
  %unsigned = uitofp i8 %b to double
  %signed = sitofp i8 %b to double
  %shift = ashr i13 %s, 2
  %left = shl i13 %shift, 1
  %u = lshr i13 %left, 3
  %extended = sext i13 %left to i64
  %tr = trunc i13 %left to i8
  %zero = zext i8 %tr to i16
  %normalized = fdiv double 0.0, 0.0
  ret float %direct, float %twice, double %unsigned, double %signed, i13 %u, i64 %extended, i16 %zero, double %normalized
}
""")
    t.compare("f0xda000001 f0xda000000 f0x406fe00000000000 f0xbff0000000000000 1023 "
              "18446744073709551612 252 f0x7ff8000000000000", ["x=-9007199791611905", "b=255", "s=-7"])
    t.compile("""llo 1
define llo @run(i8 %n, i1 %use) system 1 {
  br i1 %use, label %shift, label %other
shift:
  %x = shl i8 1, %n
  ret i8 %x
other:
  ret i8 0
}
""")
    t.compare("128", ["n=7", "use=1"])
    t.compare("", ["n=8", "use=1"], error="entry invalid shift count")
    t.compare("0", ["n=8", "use=0"])

    t.compile(COLUMN)
    args = ["result=[9]", "cols=3"]
    t.compare("result=[1]", args, flags=["--kernel-limit=2"])
    t.compare("result=[9]", args, flags=["--kernel-limit=1"],
              error="kernel execution limit exceeded in @calculate (basic block entries per output index "
                    "limited to 1, set --kernel-limit=N)")
    t.compare("result=[9]", ["result=[9]", "cols=0"], error="invalid integer division")
    invoke(t.cli, "--run-ref", t.file, 2, "--kernel-limit=0", error="invalid kernel execution limit")
    invoke(t.mpi, "-n", 2, t.runner, t.image, "--kernel-limit=-1", error="invalid kernel execution limit")
    t.reject(COLUMN.replace("urem i64 %i, %cols", "call i64 @column(i64 %i, i64 %cols)"), "recursive")
    t.reject(COLUMN.replace("call i64 @column(i64 7", "call i64 @column(i8 7"), "signature mismatch")
    t.compile("""llo 1
define kernel @stuck(&mut [i64] %out) {
  %stuck = icmp eq i64 %index, 6
  br label %repeat
repeat:
  br i1 %stuck, label %repeat, label %done
done:
  ret i64 %index
}
define llo @run(&mut [i64] %result) system %size {
  %t = launch @stuck(%result)
  wait %t
  ret void
}
""")
    t.compare("result=[8,8,8,8,8,8,8]", ["result=[8,8,8,8,8,8,8]"], flags=["--kernel-limit=3"],
              error="output index 6: kernel execution limit exceeded")
    t.compile(LOOP)
    for flags in [[], ["--kernel-limit=1000000"]]:
        t.compare("result=[999998]", ["result=[0]", "n=999998"], n=1, flags=flags, levels=("-O2",))
        t.compare("result=[0]", ["result=[0]", "n=999999"], n=1, flags=flags,
                  error="execution limit exceeded", levels=("-O2",))
    t.compare("result=[999999]", ["result=[0]", "n=999999"], flags=["--kernel-limit=1000001"], n=1)
    t.compare("result=[2,2,2]", ["result=[2,2,2]", "n=3"], flags=["--kernel-limit=4"],
              error="execution limit exceeded")
    t.compare("result=[3,3,3]", ["result=[2,2,2]", "n=3"], flags=["--kernel-limit=5"])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        test(Runner(sys.argv, work))
    print("LLO 1 numeric widths, rounding, faults and execution limits passed")
