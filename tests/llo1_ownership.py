"""Admission, simultaneous phi moves, caller-owned arrays and wait failures."""
import json
import sys
import tempfile

from llo1 import invoke, ROOT
from llo1_runner import Runner

UPDATE = """llo 1
define kernel @update(&mut [i64] %dst) {
  %old = load i64 %dst, %index
  %next = add i64 %old, 1
  ret i64 %next
}
"""

JOIN = UPDATE + """
define llo @run(&mut [i64] %data, &[i64] %cuts, i1 %cond) system 2 {
entry:
  %k = load i64 %cuts, 0
  br i1 %cond, label %left, label %right
left:
  %l, %r = split %data at %k
  %a = launch @update(%l)
  br label %join
right:
  %p, %q = split %data at %k
  %b = launch @update(%p)
  br label %join
join:
  %first = phi region [ %l, %left ], [ %p, %right ]
  %rest = phi region [ %r, %left ], [ %q, %right ]
  %job = phi ticket [ %a, %left ], [ %b, %right ]
  wait %job
  %last = load i64 %rest, 0
  ret i64 %last
}
"""

BRANCH = UPDATE + """
define llo @run(&mut [i64] %data, i64 %N, i1 %use) system 2 {
  %a = launch @update(%data)
  wait %a
  br i1 %use, label %work, label %done
work:
  %v = load i64 %data, 0
  %x = alloc i64 %N init %v
  %l, %r = split %x at 1
  %whole = merge %l, %r
  %r0 = load i64 %whole, 0
  release %whole
  ret i64 %r0
done:
  ret i64 0
}
"""

COPY = """llo 1
define kernel @copy(&[i64] %a, &mut [i64] %b) {
  %x = load i64 %a, %index
  ret i64 %x
}
define llo @run(&[i64] %a, &mut [i64] %b, &mut [i64] %c) system %size {
  %t = launch @copy(%a, %b)
  %r = load i64 %a, 0
  %u = launch @copy(%a, %c)
  wait %u
  wait %t
  ret i64 %r
}
"""


def example(name):
    return (ROOT / "examples" / f"llo1-{name}.llo").read_text()


def history(t):
    src = (ROOT / "examples/llo1-history.llo").read_text()
    for op in ["&mut", "&reduce(add)"]:
        t.compile(src.replace("&reduce(add)", op), "history")
        for n in [0, 1, 2, 7]:
            args = ["data=[" + ",".join(["5"] * n) + "]"]
            first = 1 if op == "&mut" else 6
            values = ",".join(str(x) for x in range(first, first + n))
            t.compare(f"data=[{values}]", args, placement="2,2,0")
    trace = t.work / "history.json"
    cmd = [t.mpi, "-n", 3, t.runner, t.image, "--llvos-arg=data=[0,0,0,0,0]", "--dump-arrays"]
    assert invoke(*cmd, f"--trace={trace}") == "data=[1,2,3,4,5]"
    assert invoke(*cmd, f"--replay={trace}") == "data=[1,2,3,4,5]"
    record = json.loads(trace.read_text())
    commits = [e for e in record["events"] if e[0] == "commit"]
    assert [e[2:] for e in commits] == [[i, 1] for i in range(5)], commits
    next(e for e in record["events"] if e[0] == "split" and e[-1] == 3)[-1] = 2
    trace.write_text(json.dumps(record))
    invoke(*cmd, f"--replay={trace}", error="Trace execution mismatch")

    bad = src.replace("split %all at %i", "split %all at %data.len")
    line = next(i for i, s in enumerate(bad.splitlines(), 1) if "split %all" in s)
    t.compile(bad, "bad-cut")
    args = ["--llvos-arg=data=[0,0,0,0,0]", "--dump-arrays"]
    hint = f"offset 5, length 5) at line {line}"
    assert invoke(t.cli, "--run-ref", t.file, 3, *args, error=hint) == "data=[1,0,0,0,0]"
    failure = t.work / "bad-cut.json"
    for mode in ["--llvos-broadcast", "--llvos-per-rank"]:
        options = [f"--trace={failure}"] if mode == "--llvos-broadcast" else []
        assert invoke(t.mpi, "-n", 3, t.tools / "llvos-lli", mode, t.file, *args,
                      *options, error=hint) == "data=[1,0,0,0,0]"
    assert invoke(t.mpi, "-n", 3, t.runner, t.image, *args, f"--replay={failure}",
                  error="offset 5, length 5) in @history block") == "data=[1,0,0,0,0]"


def test(t):
    history(t)
    reverse = t.compile(example("reverse"), "reverse")
    t.compare("data=[4,3,2,1]", ["data=[1,2,3,4]"], placement="2,2,0")
    t.compare("data=[]", ["data=[]"])
    actual = t.distributed(["data=4"], [["data=3:[4]", "data=0:[1]"], ["data=1:[2,3]"], []],
                           placement="2,2,0")
    assert actual == "data=[4,3,2,1]"
    assert t.distributed(["data=0"], [[], [], []]) == "data=[]"
    t.distributed(["data=4"], [["data=0:[1,2]"], ["data=1:[3,4]"], []], error="overlap")
    t.distributed(["data=4"], [["data=0:[1,2]"], ["data=3:[4]"]], error="gap")
    t.distributed(["data=4"], [["data=0:[1,2]"], []], error="cover the whole")
    t.distributed(["data=4"], [[], ["data=4:[1]"]], error="invalid external interval")
    t.reject(example("reverse").replace("wait %t", "%u = launch @reverse(%data)"), "mutable borrow")
    t.reject(example("reverse").replace("wait %t", ""), "unconsumed")
    t.reject(example("reverse").replace("ret void", "release %data\n  ret void"), "whole private")
    wait = t.compile(example("wait"), "wait")
    for a, first in [(16, 1), (8, 0)]:
        t.compare(f"a=[{a}]\nb=[1]", ["a=[8]", "b=[1]", f"first={first}"],
                  placement="2,2,2", error="failed at wait: output index 0: load out of bounds")

    carry = t.compile(example("carry"), "carry")
    for n in [0, 1, 12]:
        t.compare(f"{n} {2*(n+1)}", [f"n={n}"], n=4, placement="2,0,0,2")
    invoke(t.mpi, "-n", 3, t.tools / "llo1-api-test", reverse, wait, carry)
    t.reject(example("carry").replace("[ %b, %entry ]", "[ %a, %entry ]"), "duplicate linear")
    t.reject(example("carry").replace("%b = alloc i64 8", "%b = alloc i64 9"), "inconsistent ownership")
    t.reject(example("carry").replace("wait %job\n  %again", "%again"), "mutable borrow")
    t.reject(example("carry").replace("wait %job", "wait %first"), "already waited")
    t.reject(example("carry").replace("wait %t", ""), "inconsistent ownership")
    t.reject(example("carry").replace("%more = icmp ult i64 %i", "%more = icmp ult i64 %next"), "dominance")

    t.compile(JOIN)
    for cond in [0, 1]:
        t.compare("data=[2,3,3,4]\n3", ["data=[1,2,3,4]", "cuts=[2]", f"cond={cond}"], placement="2,0")
    for cut in [0, 4, -1]:
        t.compare("data=[1,2,3,4]", ["data=[1,2,3,4]", f"cuts=[{cut}]", "cond=1"],
                  error="strictly inside", levels=("-O2",))
    t.reject(JOIN.replace("%p, %q = split %data at %k", "%p, %q = split %data at 2"), "inconsistent")
    t.reject(JOIN.replace("@update(%p)", "@update(%q)"), "inconsistent")
    t.reject(JOIN.replace("[ %p, %right ]", "[ %q, %right ]"), "duplicate linear")
    t.reject(JOIN.replace("wait %job", "wait %job\n  wait %job"), "already waited")
    t.reject(JOIN.replace("wait %job", "%v = load i64 %first, 0\n  wait %job"), "mutable borrow")
    t.reject(JOIN.replace("wait %job", "wait %job\n  %x = merge %rest, %first"), "ascending order")

    t.compile(BRANCH)
    t.compare("data=[9]\n0", ["data=[8]", "N=0", "use=0"])
    t.compare("data=[9]", ["data=[8]", "N=0", "use=1"], error="invalid allocation length")
    t.compare("data=[9]\n9", ["data=[8]", "N=2", "use=1"])
    t.reject(BRANCH.replace("alloc i64 %N", "alloc i64 %v"), "known at startup")
    t.reject(BRANCH.replace("merge %l, %r", "merge %r, %l"), "ascending order")
    t.reject(BRANCH.replace("%whole = merge %l, %r", "release %l"), "undefined value")
    t.reject(BRANCH.replace("%whole = merge %l, %r", "release %l\n  %whole = merge %l, %r"), "whole private")
    t.reject(BRANCH.replace("wait %a", "%l1, %r1 = split %data at 1\n  wait %a"), "mutable borrow")

    t.compile(COPY)
    t.compare("b=[4,2]\nc=[4,2]\n4", ["a=[4,2]", "b=[1,1]", "c=[8,8]"])
    t.compare("b=[]\nc=[]\n4", ["a=[4,2]", "b=[]", "c=[]"])
    t.compare("b=[1,1]\nc=[4]", ["a=[4]", "b=[1,1]", "c=[8]"],
              error="output index 1")
    t.reject(COPY.replace("@copy(%a, %b)", "@copy(%a, %a)"), "read-only")
    t.reject(COPY.replace("@copy(%a, %c)", "@copy(%a, %b)"), "mutable borrow")
    t.reject(COPY.replace("load i64 %a, 0", "load i64 %b, 0"), "mutable borrow")
    t.reject(COPY.replace("load i64 %a, %index", "load i32 %a, %index"), "readable slice")
    t.reject(COPY.replace("ret i64 %x", "ret i64 %a"), "undefined value")
    t.reject(COPY.replace("ret i64 %x", "ret i64 %a.base"), "undefined value")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        test(Runner(sys.argv, work))
    print("LLO 1 ownership, loop and caller buffer checks passed")
