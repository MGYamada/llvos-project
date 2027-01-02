"""Compare the launch read plan, observed MPI payloads, and reference results."""
import json
import sys
import tempfile

from llo1 import ROOT, invoke
from llo1_runner import Runner


ADD = """llo 1
define kernel @add(&[i64] %x, &[i64] %z, &mut [i64] %y) {
  %a = load i64 %x, %index
  %b = load i64 %z, %index
  %old = load i64 %y, %index
  %sum = add i64 %a, %b
  %v = add i64 %sum, %old
  ret i64 %v
}
define llo @run() system %size {
  %u = alloc i64 8200 init 5
  %v = alloc i64 8200 init 7
  %w = alloc i64 8200 init 11
  %l, %x = split %u at 8
  %m, %z = split %v at 8
  %r, %y = split %w at 8
  %job = launch @add(%x, %z, %y)
  wait %job
  %last = load i64 %y, 8191
  %p = merge %l, %x
  %q = merge %m, %z
  %s = merge %r, %y
  release %p
  release %q
  release %s
  ret i64 %last
}
"""


def broadcasts(t):
    reversed_z = ADD.replace("%b = load i64 %z, %index", """%last = sub i64 %z.len, 1
  %j = sub i64 %last, %index
  %b = load i64 %z, %j""")
    # Equal slice lengths alone do not imply matching local chunks.
    shifted_x = ADD.replace("8200 init 5", "8204 init 5").replace("split %u at 8", "split %u at 12")
    for src, whole_inputs, index_only in [(ADD, 0, ["x", "z", "y"]),
                                          (reversed_z, 1, ["x", "y"]),
                                          (shifted_x, 1, ["x", "z", "y"])]:
        t.compile(src)
        for path in [t.file, t.image]:
            desc = json.loads(invoke(t.cli, "--inspect", path, "--json"))
            params = desc["kernels"][0]["parameters"]
            assert all(p["snapshot"] for p in params), params
            assert [p["name"] for p in params if p["indexOnly"]] == index_only, params
        for ranks in (2, 4):
            got = invoke(t.mpi, "-n", ranks, t.tools / "llo1-broadcasts-test", whole_inputs * 8192 * 8,
                         t.image, placement="1,1,0,2" if ranks == 4 else None)
            assert got == "23", got


TWO_LAUNCHES = """llo 1
define kernel @step(&[i8] %src, &mut [i16] %dst, i1 %guard) {
  %old = load i16 %dst, %index
  %outside = icmp uge i64 %index, %src.len
  %skip = and i1 %outside, %guard
  br i1 %skip, label %keep, label %read
keep:
  ret i16 %old
read:
  %x = load i8 %src, %index
  %a = zext i8 %x to i16
  %i = trunc i64 %index to i16
  %n = trunc i64 %src.len to i16
  %b = add i16 %a, %i
  %c = add i16 %b, %n
  %v = add i16 %old, %c
  ret i16 %v
}
define llo @run(&[i8] %a, &[i8] %b, &mut [i16] %y, i64 %cut, i1 %guard) system 5 {
  %ap, %x = split %a at %cut
  %bp, %z = split %b at %cut
  %yp, %dst = split %y at %cut
  %first = launch @step(%x, %dst, %guard)
  wait %first
  %next = launch @step(%z, %dst, %guard)
  wait %next
  ret void
}
"""


def values(name, xs):
    return name + "=[" + ",".join(map(str, xs)) + "]"


def chunks(t):
    t.compile(TWO_LAUNCHES, "chunks")
    # The first input is aligned. Reusing the same launch storage for
    # the second kernel must reset its base when the layout changes.
    for length, other, cut, guard in [(13, 13, 2, 0), (13, 15, 2, 0), (13, 10, 2, 1),
                                      (13, 10, 2, 0), (13, 3, 2, 1), (3, 3, 1, 0)]:
        a = [2 * j + 1 for j in range(length)]
        b = [100 - 3 * j for j in range(other)]
        y = [1000 + 10 * j for j in range(length)]
        args = [values("a", a), values("b", b), values("y", y), f"cut={cut}", f"guard={guard}"]
        error = None
        if length > other and not guard:
            error = f"failed at wait: output index {other - cut}: load out of bounds"
        for src in ([a] if error else [a, b]):
            for j in range(cut, min(length, len(src))):
                y[j] += src[j] + j - cut + len(src) - cut
        expected = values("y", y)
        # Ranks 0 and 2 have disjoint chunks. Ranks 1 and 3 are idle.
        layout = "2,0,2,0,2"
        t.compare(expected, args, error=error, n=4, placement=layout)
        if other == 10:
            trace = t.work / f"guard{guard}.json"
            cmd = [t.mpi, "-n", 4, t.runner, t.image, "--dump-arrays", *("--llvos-arg=" + a for a in args)]
            assert invoke(*cmd, "-O0", f"--trace={trace}", error=error, placement=layout) == expected
            assert invoke(*cmd, "-O2", f"--replay={trace}", error=error, placement=layout) == expected

    # A single non-index load in a branch vetoes locality for the entire
    # formal, even when this run never executes that branch.
    mixed = TWO_LAUNCHES.replace("  ret i16 %old", """  %extra = load i8 %src, 0
  %wide = zext i8 %extra to i16
  ret i16 %wide""")
    t.compile(mixed)
    desc = json.loads(invoke(t.cli, "--inspect", t.file, "--json"))
    assert [p["indexOnly"] for p in desc["kernels"][0]["parameters"]] == [False, True, False]
    t.compare("y=[0,27,33,10,10]",
              ["a=[0,1,2,3,4]", "b=[0,10,11]", "y=[0,10,12,20,24]", "cut=1", "guard=1"])
    t.compare("y=[0,29,35,47,55]",
              ["a=[0,1,2,3,4]", "b=[0,10,11,12,13]", "y=[0,10,12,20,24]", "cut=1", "guard=1"])

    # Empty caller arrays are legal even though a split must be interior.
    t.compile(TWO_LAUNCHES.split("define llo")[0] + """define llo @run(&[i8] %x, &mut [i16] %y, i1 %g) system 5 {
  %t = launch @step(%x, %y, %g)
  wait %t
  ret void
}
""")
    t.compare("y=[]", ["x=[]", "y=[]", "g=0"])
    t.compare("y=[9,8]", ["x=[]", "y=[9,8]", "g=1"])
    t.compare("y=[9,8]", ["x=[]", "y=[9,8]", "g=0"], error="failed at wait: output index 0")

    gather = (ROOT / "examples/llo1-gather.llo").read_text()
    t.compile(gather)
    desc = json.loads(invoke(t.cli, "--inspect", t.image, "--json"))
    assert [p["indexOnly"] for p in desc["kernels"][0]["parameters"]] == [False, True, False, False]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        runner = Runner(sys.argv, work)
        broadcasts(runner)
        chunks(runner)
    print("Kernel transfer checks passed")
