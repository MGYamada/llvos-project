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
  %copy = select i1 1, double %x, double 0.0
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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        runner = Runner(sys.argv, work)
        outline(runner)
    print("Specialized entry checks passed")
