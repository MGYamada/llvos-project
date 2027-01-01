"""LLO scalar syntax, element argument sources, maxima and row-major slices."""

import json
from pathlib import Path
import sys
import tempfile

from control import bad, example
from launch import Campaign
from native import check, run
from slices import PLACEMENT, fp, show, values


def inspect(c, path):
    report, _ = run([c.compiler, "--inspect", path, "--json"], env=c.env)
    return json.loads(report)


def elements(c):
    src = example("scale-max")
    out, _, _ = c.launch(c.build("max-all", src), 4, **PLACEMENT)
    check(values(out) == [fp(0.875)] * 5, out)
    src = src.replace("%m.field, %m = reduce.maximum double %w on all", "%m.field = reduce.fadd double %w")
    for n, (value, sources) in enumerate([
            ("0.125", ["index", "literal"]), ("%h", ["index", "uniform"]),
            ("0.125", ["literal", "index"])]):
        text = src.replace("launch @scale.each(%x, %h)", f"launch @scale.each(%x, {value})")
        if n == 2:
            text = text.replace("@scale(double %i, double %value)", "@scale(double %value, double %i)")
        image = c.build(f"args{n}", text)
        report = inspect(c, image[0])
        call, = report["calls"]
        check(call["indexOrigin"] == "absolute" and call["argumentSources"] == sources, call)
        check([l["access"] for l in report["loans"]] == ["write", "read"], report)
        out, _, capture = c.launch(image, 4, **PLACEMENT)
        check(values(out) == [fp(3.5)], out)
        for path in capture.glob("*.llvtrace"):
            check("halo-" not in path.read_text(), path)

    update = src.replace("define llo", """define kernel @twice(inout double %x) {
  %old = load double %x, %index
  %v = fmul double %old, 2.0
  store double %v to %x
  ret void
}
define llo""").replace("  %w =", """  %j = launch @twice(%x)
  wait %j
  %w =""")
    out, _, _ = c.launch(c.build("in-place", update), 4, **PLACEMENT)
    check(values(out) == [fp(7)], out)
    bad(c, update.replace("  wait %t\n", ""), "wait %t")
    loop = src.replace("  %h = fadd double 0.0, 0.125", """  br label %repeat
repeat:
  %i = phi i64 [ 1, %entry ], [ %next, %repeat ]
  %h = uitofp i64 %i to double""").replace("@boot() {", "@boot() {\nentry:").replace(
        "  wait %t", """  wait %t
  %next = add i64 %i, 1
  %more = icmp ult i64 %i, 3
  br i1 %more, label %repeat, label %done
done:""")
    out, _, _ = c.launch(c.build("loop", loop), 4, **PLACEMENT)
    check(values(out) == [fp(84)], out)
    unary = c.build("unary", """llo 1
system @s = ring 5
define kernel @fill.each(write i64 %dst, i64 %value) {
  %result = call i64 @fill(i64 %value)
  store i64 %result to %dst
  ret void
}

define kernel @square.each(inout i64 %dst) {
  %v0 = load i64 %dst, %index
  %result = call i64 @square(i64 %v0)
  store i64 %result to %dst
  ret void
}

define llo @boot() {
  %a = alloc i64 7 across all
  %n = urem i64 10, 7
  %t = launch @fill.each(%a, %n)
  wait %t
  %u = launch @square.each(%a)
  wait %u
  %v = launch @square.each(%a)
  wait %v
  %w = borrow.window read %a on 0
  %r = reduce.umax i64 %w
  close %w
  print i64 %r
  release %a
  ret void
}
""")
    report = inspect(c, unary[0])
    check([s["argumentSources"] for s in report["calls"]] ==
          [["uniform"], ["output"], ["output"]], report)
    out, _, _ = c.launch(unary, 4, **PLACEMENT)
    check(values(out) == [81], out)
    for name in ("ssh", "leapfrog"):
        c.launch(c.build(name, example(name)), 4, LLVOS_PLACEMENT="1,3,0,3,0,1,0")


SCALARS = """llo 1
system @s = ring 5
define double @scale(i64 %i, double %h) {
  %q = udiv i64 %i, 2
  %v = uitofp i64 %q to double
  %a = fmul double %v, %h
  %test = icmp eq i64 %i, 1
  %r = select i1 %test, double 1.0, double %a
  ret double %r
}
define kernel @root(read double %x, write double %y) {
  %u = load double %x, %index
  %r = call double @llvm.sqrt.f64(double %u)
  store double %r to %y
  ret void
}
define kernel @scale.each(write double %dst, double %value) {
  %absolute = add i64 %dst.base, %index
  %result = call double @scale(i64 %absolute, double %value)
  store double %result to %dst
  ret void
}

define llo @boot(double %scale) {
  %x = alloc double 8 across all
  %y = alloc double 8 across all
  %h = call double @llvm.sqrt.f64(double %scale)
  %t = launch @scale.each(%x, %h)
  wait %t
  %j = launch @root(%x, %y)
  wait %j
  %w = borrow.window read %y on 0
  %v = reduce.fadd double %w
  print double %v
  close %w
  release %y
  release %x
  ret void
}
"""


def scalars(c, tools):
    path = c.root / "scalar.llo"
    path.write_text(SCALARS)
    job = c.root / "scalar.bc"
    run([tools / "llvos-opt", "-O2", path, "-o", job], env=c.env)
    arg = "--llvos-arg=scale=16"
    env = c.settings(**PLACEMENT)
    ref, _ = run([c.compiler, "--run-ref", path, 4, arg], env=env)
    out, _ = run([c.launcher, "-n", 4, tools / "llvos-lli", job, arg], env=env)
    check(values(ref) == values(out) == ["f0x403195c653b5e21e"], (ref, out))
    for old, new in [
            ("%r = call double @llvm.sqrt.f64(double %u)", "%r = lshr i64 8, %index"),
            ("%h = call double @llvm.sqrt.f64(double %scale)", "%h = shl i64 1, %size")]:
        line = SCALARS[:SCALARS.index(old)].count("\n") + 1
        d = bad(c, SCALARS.replace(old, new), "literal shift count")
        check(d["line"] == line and "0..63" in d["suggestion"], d)
    alias = bad(c, SCALARS.replace("@root(%x, %y)\n",
                                   "@root(%x, %x)\n"), "arguments 1 and 2")
    check("[0,8)" in alias["message"] and "disjoint" in alias["suggestion"], alias)
    old = example("scale-max")
    bad(c, old.replace("double", "f64"), "float or double")
    bad(c, old.replace("fmul double %i, %h", "sqrt double %i"), "unsupported")
    bad(c, old.replace("fmul double %i, %h", "select i1 %i, double 1.0, double %h"))
    bad(c, SCALARS.replace("udiv i64 %i, 2", "urem i64 %i, 0"), "nonzero i64 literal")
    bad(c, SCALARS.replace("udiv i64 %i, 2", "udiv i64 %i, %i"), "nonzero i64 literal")


def maxima(c):
    # The replicated maximum is a uniform scalar on idle ranks too.
    convergence = example("region-converge").replace("reduce.fadd", "reduce.maximum")
    out, _, _ = c.launch(c.build("convergence", convergence), 4, **PLACEMENT)
    check(values(out).count(6) == 1 and values(out).count("f0x3f0c200000000000") == 5, out)

    # A high-bit leaf at the last PID survives an odd tree. A signed
    # comparison, a sum or simply taking the first leaf would all differ.
    shared = c.build("unsigned", """llo 1
system @s = ring 5
define i64 @leaf(i64 %i) {
  %last = icmp eq i64 %i, 4
  %word = select i1 %last, i64 9223372036854775808, i64 7
  ret i64 %word
}
define llo @boot() {
  %g = spawn @leaf(i64 %pid) on all
  %v = wait %g
  %m.field, %m = reduce.umax i64 %v on all
  print i64 %m.field
  ret void
}
""")
    out, _, _ = c.launch(shared, 4, **PLACEMENT)
    check(values(out) == [2**63] * 5, out)
    defs = ["llo 1", "system @s = ring 5"]
    body = ["define llo @boot() {"]
    expected = []
    for ty, raw, canonical, minus, zero in [
            ("double", "f0xfff0000000000123", fp(float("nan")), fp(-0.), fp(0.)),
            ("float", "f0xff800123", fp(float("nan"), "f"), fp(-0., "f"), fp(0., "f")),
            ("i64", str(2**64-1), 2**64-1, 0, 0)]:
        defs.append(f"""define {ty} @copy{ty}({ty} %x) {{
  ret {ty} %x
}}""")
        reduction = "reduce.umax" if ty == "i64" else "reduce.maximum"
        defs.append(f"""define kernel @fill{ty}(write {ty} %dst, {ty} %value) {{
  store {ty} %value to %dst
  ret void
}}""")
        cases = [(raw, canonical)]
        if ty != "i64":
            cases += [("-0.0", minus), ("-2.5", fp(-2.5, "d" if ty == "double" else "f"))]
            defs.append(f"""define {ty} @zeros{ty}(i64 %i) {{
  %first = icmp eq i64 %i, 0
  %x = select i1 %first, {ty} -0.0, {ty} 0.0
  ret {ty} %x
}}""")
            defs.append(f"""define kernel @seed{ty}(write {ty} %dst) {{
  %i = add i64 %dst.base, %index
  %v = call {ty} @zeros{ty}(i64 %i)
  store {ty} %v to %dst
  ret void
}}""")
            cases.append((None, zero))
        body.append(f"%a{ty} = alloc {ty} 7 across all")
        for arg, result in cases:
            i = len(expected)
            f = f"@copy{ty}({ty} {arg})" if arg else f"@zeros{ty}(i64 %pid)"
            launch = f"@fill{ty}(%a{ty}, {arg})" if arg else f"@seed{ty}(%a{ty})"
            body.append(f"""%t{i} = launch {launch}
wait %t{i}
%w{i} = borrow.window read %a{ty} on 0
%s{i} = {reduction} {ty} %w{i}
close %w{i}
print {ty} %s{i}
%g{i} = spawn {f} on all
%x{i} = wait %g{i}
%m{i} = {reduction} {ty} %x{i}
print {ty} %m{i}""")
            expected.extend([result, result])
            if arg == raw and ty != "i64":
                body.append(f"""%one{i} = borrow.window read %a{ty} from 3 count 1 on 0
%bit{i} = {reduction} {ty} %one{i}
close %one{i}
print {ty} %bit{i}""")
                expected.append(raw)
        body.append(f"release %a{ty}")
    image = c.build("maximum", "\n".join(defs + body + ["ret void", "}"]))
    for ranks, opts in [(1, {}), (4, PLACEMENT)]:
        out, _, capture = c.launch(image, ranks, **opts)
        check(values(out) == expected, (expected, out))
    for ext, token, replacement in [("llvproto", "max-pair ", "fp-add "),
                                     ("llvtrace", "read-max ", "read ")]:
        trace = next(p for p in capture.glob("*." + ext) if token in p.read_text())
        text = trace.read_text()
        trace.write_text(text.replace(token, replacement, 1))
        run([c.compiler, "--check-traces", image[0], 4, capture, "--lifetime"],
            env=c.settings(**PLACEMENT), success=False)
        trace.write_text(text)


def pointwise_views(c, tools):
    # The same helper can use a stencil on complete allocations and
    # slice-relative loads on two disjoint parts of one allocation.
    source = """llo 1
system @s = ring 5
define internal i64 @inc(i64 %x) {
  %next = add i64 %x, 1
  ret i64 %next
}
define kernel @seed(write i64 %dst) {
  store i64 %index to %dst
  ret void
}
define kernel @map(read i64 %src, write i64 %dst) {
  %x = load i64 %src, %index
  %y = call i64 @inc(i64 %x)
  store i64 %y to %dst
  ret void
}
define kernel @squares(read i64 %src, write i64 %dst) {
  %x = load i64 %src, %index
  %y = call i64 @square(i64 %x)
  store i64 %y to %dst
  ret void
}
define llo @boot() {
  %a = alloc i64 8 across all
  %b = alloc i64 8 across all
  %c = alloc i64 4 across all
  %init = launch @seed(%a)
  wait %init
  %t = launch @map(%a, %b)
  wait %t
  %lo, %hi = split %b at 4
  %u = launch @map(%hi, %lo)
  wait %u
  %v = launch @squares(%lo, %c)
  wait %v
  %p = launch @map(%c, %hi)
  wait %p
  %whole = merge %lo, %hi
  %q = launch @map(%whole, %a)
  wait %q
  %w = borrow.window read %a on 0
  %sum = reduce.add i64 %w
  close %w
  print i64 %sum
  release %whole
  release %a
  release %c
  ret void
}
"""
    path, exe = c.build("pointwise", source)
    bc = path.with_suffix(".bc")
    run([tools / "llvos-as", path, "-o", bc], env=c.env)
    calls = inspect(c, bc)["calls"][1:]
    check([call["operation"] for call in calls] == ["launch", "kernel", "kernel", "kernel", "launch"], calls)
    check([call["kernel"]["name"] for call in calls[1:4]] == ["@map", "@squares", "@map"], calls)
    expected = [sum(x + 1 + x*x + 2 for x in range(6, 10))]
    for n, opts in [(1, {}), (4, PLACEMENT)]:
        out, _, _ = c.launch((bc, exe), n, **opts)
        check(values(out) == expected, out)

    # Force the general path even on whole allocations. Keep the helper's
    # return attributes and check its attribute group during inlining.
    general = source.replace("define internal i64 @inc(i64 %x) {",
                             "define private noundef i64 @inc(i64 noundef %x) #0 {").replace(
        "define kernel @seed", "attributes #0 = { nounwind memory(none) }\ndefine kernel @seed").replace(
        "store i64 %y to %dst", "%same = add i64 %y, 0\n  store i64 %same to %dst", 1)
    image = c.build("private-helper", general)
    out, _, _ = c.launch(image, 4, **PLACEMENT)
    check(values(out) == expected, out)
    bad(c, general.replace("nounwind", "noreturn"), "unsupported function attribute noreturn")
    bad(c, source.replace("internal i64 @inc", "internal double @inc").replace(
        "ret i64 %next", "ret double 0.0"), "kernel result type differs from @inc")
    bad(c, source.replace("@map(%hi, %lo)", "@map(%hi, %hi)"), "conflict")
    bad(c, source.replace("  wait %u\n", ""), "wait %u")


def pointwise_lengths(c, tools):
    # Independent parameters look equal when the unbound template is checked.
    shared = example("device")
    independent = shared.replace("@boot(i64 %N)", "@boot(i64 %N, i64 %M)").replace(
        "%y = alloc i64 %N", "%y = alloc i64 %M")
    fixed = independent.replace("@boot(i64 %N, i64 %M)", "@boot()").replace(
        "alloc i64 %N", "alloc i64 8").replace("alloc i64 %M", "alloc i64 4")
    path, exe = c.build("longer-input", fixed)
    out, _, _ = c.launch((path, exe), 4)
    check(values(out) == [14], out)
    check(inspect(c, path)["calls"][-1]["operation"] == "kernel", path)

    src = c.root / "lengths.llo"
    src.write_text(shared)
    check(inspect(c, src)["calls"][-1]["operation"] == "launch", src)
    src.write_text(independent)
    bc = src.with_suffix(".bc")
    run([tools / "llvos-as", src, "-o", bc], env=c.env)
    check(inspect(c, bc)["calls"][-1]["operation"] == "kernel", bc)
    ref = [c.compiler, "--run-ref", src, 4]
    mpi = [c.launcher, "-n", 4, tools / "llvos-lli", bc]
    for cmd in (ref, mpi):
        out, _ = run([*cmd, "--llvos-arg=N=8", "--llvos-arg=M=4"], env=c.env)
        check(values(out) == [14], out)
        out, err = run([*cmd, "--llvos-arg=N=4", "--llvos-arg=M=8"], env=c.env, success=False)
        check(not out and err.count("lane 4: argument 1: index 4 outside slice of length 4") == 1, err)


SPLIT = """llo 1
system @s = ring 5
define i64 @scale(i64 %i, i64 %factor) {
  %x = mul i64 %i, %factor
  ret i64 %x
}
define kernel @copy(read i64 %a shape [2,4], write i64 %b shape [2,4]) {
  %x = load i64 %a, [%b.row, %b.col]
  store i64 %x to %b
  ret void
}
define kernel @scale.each(write i64 %dst, i64 %value) {
  %absolute = add i64 %dst.base, %index
  %result = call i64 @scale(i64 %absolute, i64 %value)
  store i64 %result to %dst
  ret void
}

define llo @boot() {
  %mem = alloc i64 16 across all
  %a, %b = split %mem at 8
  %t = launch @scale.each(%b, 2)
  wait %t
  %u = launch @copy(%b, %a)
  wait %u
  %w = borrow.window read %a on 0
  %r = reduce.add i64 %w
  close %w
  print i64 %r
  %all = merge %a, %b
  release %all
  ret void
}
"""


def shapes(c, tools):
    text = example("matmul-2d").replace("  release %C", show("C", 4, "double") + "  release %C")
    path = c.root / "gemm.llo"
    path.write_text(text)
    bc, exe = c.root / "matrix.bc", c.root / "matrix"
    run([tools / "llvos-as", path, "-o", bc], env=c.env)
    run([c.compiler, bc, "-o", exe], env=c.env)
    out, _, _ = c.launch((bc, exe), 4, **PLACEMENT)
    check(values(out) == [fp(n) for n in [163, 22, 28, 49, 64]], out)
    call = inspect(c, bc)["calls"][-1]
    check(call["indexOrigin"] == "relative" and
          call["kernel"]["params"][0]["shape"] == [2, 3], call)
    out, _, _ = c.launch(c.build("split", SPLIT), 4, **PLACEMENT)
    check(values(out) == [2 * sum(range(8, 16))], out)
    bad(c, SPLIT.replace("[2,4]", "[2,3]", 1), "expected shape")
    bad(c, SPLIT.replace("[2,4]", "[2,0]", 1), "positive dimensions")
    bad(c, SPLIT.replace("[2,4]", f"[{2**59},4]", 1), "positive dimensions")
    bad(c, SPLIT.replace(" shape [2,4]", "", 1), "requires a shape")
    for coords, why in [("0, 4", "column 4"), ("2, 0", "row 2")]:
        reason = "lane 0: argument 1: " + why + " outside slice shape"
        path, exe = c.build(why.replace(" ", ""), SPLIT.replace("%b.row, %b.col", coords))
        _, err = run([c.compiler, "--run-ref", path, 4], env=c.env, success=False)
        check(reason in err, err)
        out, err = run([c.launcher, "-n", 4, exe], env=c.settings(**PLACEMENT),
                       success=False, expected_exit=2)
        check(not out and err.count(reason) == 1, (out, err))
    dynamic = c.root / "sized.llo"
    dynamic.write_text(text.replace("@boot()", "@boot(i64 %N)").replace("alloc double 6", "alloc double %N"))
    out, _ = run([c.compiler, "--run-ref", dynamic, 4, "--llvos-arg=N=6"], env=c.env)
    check(values(out)[0] == fp(163), out)
    _, err = run([c.compiler, "--run-ref", dynamic, 4, "--llvos-arg=N=7"], env=c.env, success=False)
    check("shape" in err, err)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="llvos-language-") as tmp:
        campaign = Campaign(Path(tmp), *map(Path, sys.argv[1:]))
        bin_dir = Path(campaign.env["LLVOS_LINK_CONFIG"]).parent / "bin"
        elements(campaign)
        scalars(campaign, bin_dir)
        maxima(campaign)
        pointwise_views(campaign, bin_dir)
        pointwise_lengths(campaign, bin_dir)
        shapes(campaign, bin_dir)
