"""Per-slice publication, reduction ordering and non-uniform remote reads."""
import json
import sys
import tempfile

from llo1 import ROOT, invoke
from llo1_runner import Runner


def reduction(ty, op):
    return f"""llo 1
define kernel @contribute(&reduce({op}) [{ty}] %out, {ty} %value) {{
  ret {ty} %value
}}
define llo @run(&mut [{ty}] %out, {ty} %v) system %size {{
  %a = launch @contribute(%out, %v)
  wait %a
  ret void
}}
"""


SAME = """llo 1
define kernel @both(&reduce(add) [double] %s, &reduce(add) [double] %t, double %x, double %y) {
  ret double %x, double %y
}
define llo @run(&mut [double] %s, i1 %reverse) system 2 {
  %a = launch @both(%s, %s, -1e16, 1.0)
  %b = launch @both(%s, %s, 1.0, 3.0)
  br i1 %reverse, label %ba, label %ab
ba:
  wait %b
  wait %a
  ret void
ab:
  wait %a
  wait %b
  ret void
}
"""

CONDITIONAL = """llo 1
define kernel @add(&reduce(add) [i64] %out, i64 %value) {
  ret i64 %value
}
define llo @run(&mut [i64] %sum, i1 %flag) system %size {
  %a = launch @add(%sum, 2)
  br i1 %flag, label %extra, label %join
extra:
  %b = launch @add(%sum, 3)
  wait %b
  br label %join
join:
  wait %a
  %v = load i64 %sum, 0
  ret i64 %v
}
"""

PARTIAL = """llo 1
define kernel @add(&reduce(add) [i64] %out, i64 %value) {
  ret i64 %value
}
define kernel @fault(&mut [i64] %out) {
  %v = load i64 %out, %out.len
  ret i64 %v
}
define llo @run(&mut [i64] %sum, &mut [i64] %target, i64 %cut) system 2 {
  %left, %right = split %sum at %cut
  %a = launch @add(%left, 3)
  %b = launch @add(%right, 4)
  %c = launch @add(%right, 5)
  %bad = launch @fault(%target)
  wait %a
  wait %c
  wait %bad
  wait %b
  ret void
}
"""


def test(t):
    sample = (ROOT / "examples/llo1-reduce.llo").read_text()
    t.compile(sample)
    t.compare("sum=[9,7,6]\nproduct=[24,0,18446744073709551604]",
              ["sum=[2,0,-1]", "product=[2,0,-1]"])
    t.compare("sum=[]\nproduct=[]", ["sum=[]", "product=[]"])
    t.reject(sample.replace("ret i64 %x, i64 %x", "%v = load i64 %sum, 0\n  ret i64 %v, i64 %x"),
             "readable slice")
    t.reject(sample.replace("@contribute(%sum, %product", "@contribute(%sum, %sum"), "reduction borrow")
    t.reject(sample.replace("wait %a", "%v = load i64 %sum, 0\n  wait %a"), "reduction borrow")
    t.reject(sample.replace("wait %a", "%l, %r = split %sum at 1\n  wait %a"), "reduction borrow")
    t.reject(sample.replace("reduce(add)", "reduce(max)"), "invalid reduction")
    t.reject(sample.replace("reduce(add)", "reduce(foo)"), "unknown reduction")
    t.reject(SAME.replace("reduce(add)", "reduce(umax)"), "invalid reduction")
    t.reject(SAME.replace("&reduce(add) [double] %t", "&mut [double] %t"), "reduction borrow")

    t.compile(SAME)
    for n, layout in [(1, "0,0"), (3, "2,0"), (4, "1,1")]:
        for reverse in [0, 1]:
            t.compare("s=[f0x4014000000000000]", ["s=[1e16]", f"reverse={reverse}"],
                      n=n, placement=layout, levels=("-O2",))
    t.compile(CONDITIONAL)
    for flag in [0, 1]:
        result = 15 if flag else 12
        t.compare(f"sum=[{result}]\n{result}", ["sum=[10]", f"flag={flag}"])
    t.compile(PARTIAL)
    t.compare("sum=[5,6,4,5]\ntarget=[7]", ["sum=[2,3,4,5]", "target=[7]", "cut=2"],
              error="failed at wait", placement="0,2")
    t.compare("sum=[5,7,8,9]\ntarget=[]", ["sum=[2,-2,-1,0]", "target=[]", "cut=1"], placement="2,0")

    for op, expected in [("smax", 1), ("smin", 255), ("umax", 255), ("umin", 1), ("add", 0), ("mul", 255)]:
        t.compile(reduction("i8", op))
        t.compare(f"out=[{expected}]", ["out=[-1]", "v=1"], levels=("-O2",))
    for op in ["min", "max"]:
        t.compile(reduction("float", op))
        zero = "80000000" if op == "min" else "00000000"
        t.compare(f"out=[f0x{zero},f0x7fc00000]", ["out=[-0,f0xffc00001]", "v=0.0"])
        t.compare("out=[f0x7fc00000]", ["out=[1]", "v=f0x7f800007"])
        t.compile(reduction("double", op))
        t.compare(f"out=[f0x{zero}00000000,f0x7ff8000000000000]",
                  ["out=[0,f0xfff8000000001234]", "v=-0.0"], levels=("-O2",))
    t.compile(reduction("float", "mul"))
    t.compare("out=[f0x7fc00000,f0x80000000]", ["out=[f0x7f800000,-1]", "v=0.0"])

    # Same lane count, different storage offsets, widths and physical owners.
    t.compile("""llo 1
define kernel @multi(&mut [i64] %a, &mut [i8] %b, &reduce(add) [i16] %c) {
  %value = add i64 %index, 11
  %b8 = trunc i64 %value to i8
  %c16 = trunc i64 %value to i16
  ret i64 %value, i8 %b8, i16 %c16
}
define llo @run(&mut [i64] %a, &mut [i8] %b, &mut [i16] %c) system 8 {
  %a0, %a1 = split %a at 2
  %b0, %b1 = split %b at 3
  %t = launch @multi(%a1, %b0, %c)
  wait %t
  ret void
}
""")
    t.compare("a=[0,0,11,12,13]\nb=[11,12,13,0,0]\nc=[12,14,16]",
              ["a=[0,0,0,0,0]", "b=[0,0,0,0,0]", "c=[1,2,3]"], n=4, placement="2,0,1,3,0,2,1,1")

    gather = (ROOT / "examples/llo1-gather.llo").read_text()
    t.compile(gather)
    # The two loads occupy distinct blocks. The transfer plan is static
    # across ranks and independent of which lanes take the guarded branch.
    for src in [t.file, t.image]:
        desc = json.loads(invoke(t.cli, "--inspect", src, "--json"))
        params = desc["kernels"][0]["parameters"]
        assert [p["name"] for p in params if p["snapshot"]] == ["src", "indices"], params
        assert all("snapshot" not in p for p in desc["entry"]["parameters"])
    values = ["src=[10,20,30,40]", "indices=[2,0,4,1]", "dst=[9,9,9,9]"]
    for layout in ["2,0", "1,1"]:
        t.compare("dst=[30,10,0,20]", [*values, "guard=1"], placement=layout, n=4)
        t.compare("dst=[9,9,9,9]", [*values, "guard=0"], placement=layout, error="output index 2")
    t.compare("dst=[0]", ["src=[]", "indices=[0]", "dst=[9]", "guard=1"])
    t.compare("dst=[9]", ["src=[]", "indices=[0]", "dst=[9]", "guard=0"], error="output index 0")
    assert t.distributed(["src=4", "indices=4", "dst=4", "guard=1"],
                         [["src=2:[30,40]"], ["indices=0:[2,0,4,1]"], ["dst=0:[9,9,9,9]", "src=0:[10,20]"]],
                         placement="2,0") == "dst=[30,10,0,20]"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        test(Runner(sys.argv, work))
    print("LLO 1 reduction ordering, per-slice publication and indirect reads passed")
