"""Structural and differential checks for specialized LLVM code."""
import json
import sys
import tempfile

from llo1 import ROOT, invoke
from llo1_runner import Runner
from support import run


def specialize(t, args=()):
    ir = invoke(t.cli, "--emit-llvm", t.file, 3, 0, *("--llvos-arg=" + a for a in args))
    invoke(t.llvm / "opt", "-passes=verify", "-disable-output", "-", stdin=ir)
    return ir


def loads(n, name, src):
    return "".join(f"  %{name}{i} = load i64 %{src}, 0\n" for i in range(n))


def outline(t):
    # Both the handle and the length of data are live. Pass the ticket
    # over the first cut and a narrow integer and a NaN over the second.
    src = """llo 1
define double @identity(double %x) {
  ret double %x
}
define kernel @put(&mut [i64] %out, i64 %v) {
  ret i64 %v
}
define kernel @read(&mut [i64] %data, i64 %pos) {
  %value = load i64 %data, %pos
  ret i64 %value
}
define llo @run(&mut [i64] %data, i64 %pos, i64 %divisor, double %x, i8 %a) system %size {
  %first = launch @put(%data, 1)
  wait %first
""" + loads(253, "before", "data") + """  %job = launch @read(%data, %pos)
  wait %job
  %small = add i8 %a, 2
  %copy = call double @identity(double %x)
  %quotient = udiv i64 %data.len, %divisor
""" + loads(252, "after", "data") + """  %sum = add i64 %before0, %quotient
  %last = launch @put(%data, 99)
  wait %last
  ret i64 %sum, i8 %small, double %copy
}
"""
    args = ["data=[2,3,4]", "pos=2", "divisor=1", "x=f0x7ff0000000000042", "a=255"]
    t.compile(src)
    ir = specialize(t, args)
    assert ir.count("define internal i32 @llvos.part.") == 3
    assert "@llvos.part." not in invoke(t.cli, "--emit-llo-ir", t.file)
    t.compare("data=[99,99,99]\n4 1 f0x7ff0000000000042", args, placement="2,0,2")
    for index, arg, msg in [(1, "pos=3", "failed at wait: output index 0: load out of bounds"),
                            (2, "divisor=0", "invalid integer division")]:
        bad = args.copy()
        bad[index] = arg
        t.compare("data=[1,1,1]", bad, error=msg, levels=())
        for level in ("-O0", "-O2"):
            out, err = run([t.mpi, "-n", 3, t.runner, t.image, level, "--dump-arrays",
                            *("--llvos-arg=" + a for a in bad)], success=False, expected_exit=2)
            assert msg in err and out.strip() == "data=[1,1,1]", (out, err)

    # The same partition applies to an entry with no kernels.
    plain = "llo 1\ndefine llo @plain(&[i64] %data) system %size {\n"
    t.compile(plain + loads(515, "word", "data") + "  ret i64 %word514\n}\n")
    assert specialize(t, args[:1]).count("define internal i32 @llvos.part.") == 3

    # Put scalar, region and ticket phi operands in different parts.
    carry = (ROOT / "examples/llo1-carry.llo").read_text()
    carry = carry.replace("  %b = alloc", loads(255, "init", "a") + "  %b = alloc")
    carry = carry.replace("  %t = launch", loads(255, "read", "src") + "  %t = launch")
    carry = carry.replace("  %next = add", loads(254, "end", "dst") + "  %next = add")
    t.compile(carry, "carry")
    t.compare("3 8", ["n=3"], placement="1,0,1,2")
    trace = t.work / "carry.json"
    cmd = [t.mpi, "-n", 3, t.runner, t.image, "--llvos-arg=n=3"]
    assert invoke(*cmd, "-O0", f"--trace={trace}") == "3 8"
    assert invoke(*cmd, "-O2", f"--replay={trace}") == "3 8"
    blocks = [event[1] for event in json.loads(trace.read_text())["events"] if event[0] == "block"]
    assert blocks == [0, 1, 2, 1, 2, 1, 2, 1, 3], blocks


DOT = """llo 1
define kernel @gemm(&[double] %x, &[double] %y, &mut [double] %z) {
entry:
  br label %body
body:
  %i = phi i64 [ 0, %entry ], [ %j, %body ]
  %acc = phi double [ 0.0, %entry ], [ %next, %body ]
  %a = load double %x, %i
  %b = load double %y, %i
  %prod = fmul double %a, %b
  %next = fadd double %acc, %prod
  %j = add i64 %i, 1
  %again = icmp ult i64 %j, %x.len
  br i1 %again, label %body, label %done
done:
  ret double %next
}
define llo @run(&[double] %x, &[double] %y, &mut [double] %z) system %size {
  %t = launch @gemm(%x, %y, %z)
  wait %t
  ret void
}
"""


def floating(t):
    # Neither a direct product nor a scalar helper in the loop should
    # test for NaN. There is one normalization at the kernel return.
    helper = """define double @mul(double %a, double %b) {
  %p = fmul double %a, %b
  ret double %p
}
"""
    called = DOT.replace("llo 1\n", "llo 1\n" + helper).replace(
        "fmul double %a, %b\n  %next", "call double @mul(double %a, double %b)\n  %next")
    for src in [DOT, called]:
        t.compile(src)
        args = ["x=[1,2,3]", "y=[1,2,3]", "z=[0]"]
        ir = specialize(t, args)
        assert ir.count("fcmp uno") == 1 and ir.index("fcmp uno") > ir.index("b2:\n")
        t.compare("z=[f0x402c000000000000]", args)
        t.compare("z=[f0x7ff8000000000000]", ["x=[f0xfff0000000000042]", "y=[1]", "z=[0]"])
        # (1 + 2^-27) * (1 - 2^-27) rounds to 1 before addition.
        # Fusing the operations with the preceding -1 would give -2^-54.
        t.compare("z=[f0x0000000000000000]",
                  ["x=[-1,f0x3ff0000002000000]", "y=[1,f0x3feffffffc000000]", "z=[0]"])

    # Lane 0 copies the load. Lane 1 selects a computed result in a
    # helper. Lane 2 carries a computed result through the back edge.
    mixed = """llo 1
define T @pick(i1 %use, T %x, T %y) {
  %r = select i1 %use, T %x, T %y
  ret T %r
}
define T @math(T %v) {
  %p = fmul T %v, 1.0
  %r = call T @pick(i1 1, T %p, T %v)
  ret T %r
}
define kernel @choose(&[T] %src, &mut [T] %out, &mut [T] %copy) {
entry:
  %v = load T %src, %index
  %p = call T @math(T %v)
  %first = icmp ult i64 %index, 2
  %second = icmp eq i64 %index, 1
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %j, %loop ]
  %a = phi T [ %v, %entry ], [ %b, %loop ]
  %b = select i1 %first, T %a, T %p
  %j = add i64 %i, 1
  %again = icmp ult i64 %j, 2
  br i1 %again, label %loop, label %done
done:
  %r = call T @pick(i1 %second, T %p, T %a)
  ret T %r, T %v
}
define llo @run(&[T] %src, &mut [T] %out, &mut [T] %copy, T %x) system 4 {
  %t = launch @choose(%src, %out, %copy)
  wait %t
  %a = call T @math(T %x)
  %b = call T @pick(i1 0, T %a, T %x)
  ret T %a, T %b
}
"""
    for ty, raw, nan in [("float", "f0xff800042", "f0x7fc00000"),
                         ("double", "f0xfff0000000000042", "f0x7ff8000000000000")]:
        t.compile(mixed.replace("T", ty))
        values = f"[{raw},{raw},{raw}]"
        t.compare(f"out=[{raw},{nan},{nan}]\ncopy={values}\n{nan} {raw}",
                  [f"src={values}", "out=[0,0,0]", "copy=[0,0,0]", f"x={raw}"], placement="1,2,0,1")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        runner = Runner(sys.argv, work)
        outline(runner)
        floating(runner)
    print("Specialized entry and floating-point kernel checks passed")
