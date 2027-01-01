"""Replayable worker import, including LLVM's simultaneous phi semantics."""

import json
from pathlib import Path
from random import Random
import sys
import tempfile

from diagnostics import report as check_report
from launch import Campaign
from native import ROOT, check, rows, run


def old_adapter(c, config):
    fixture = ROOT / "tests/fixtures/abi7"
    path = ROOT / "examples/memory.llo"
    _, err = run([c.compiler, "--check-traces", path, 1, fixture, "--lifetime"],
                 env=c.env, success=False)
    check("unknown trace format" in err, err)
    # Unversioned symbols from the previous launcher cannot satisfy the
    # current link contract, even when the object itself is valid.
    old = (fixture / "rank-0.llvproto").read_text().splitlines()[2]
    source = c.root / "old.c"
    exe = c.root / "old"
    source.write_text("const char llvos_image[] = " + json.dumps(old) +
                      ";\nconst int llvos_shared = 0;\n")
    cmd, *flags = config.read_text().splitlines()
    _, log = run([cmd, source, *flags, "-o", exe], env=c.env, success=False)
    check("llvos_image_g1_i1_r1" in log, log)


def worker_limit(c):
    # One entry jump, (width + 3) steps per iteration and one return.
    # Vary the register count at exactly the same default fuel boundary.
    path = c.root / "wide.llo"
    for width, iterations in [(124, 7874), (7871, 127)]:
        chain = ["  %a0 = xor i64 %i, %x"]
        chain.extend(f"  %a{k} = add i64 %a{k-1}, {k}" for k in range(1, width))
        body = "\n".join(chain)
        source = f"""llo 1
define i64 @wide(i64 %x) {{
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %j, %loop ]
{body}
  %j = add i64 %i, 1
  %c = icmp ult i64 %j, {iterations}
  br i1 %c, label %loop, label %done
done:
  ret i64 %a{width-1}
}}
define llo @boot() {{
  %t = spawn @wide(i64 %pid) on 0
  wait %t
  ret void
}}
"""
        path.write_text(source)
        out, _ = run([c.compiler, "--run-ref", path, 1], env=c.env)
        expected = width * (width - 1) // 2 + iterations - 1
        check(rows(out) == {(0, 0): [(0, expected)]}, out)
        path.write_text(source.replace("entry:", "entry:\n  %extra = add i64 %x, 0"))
        _, err = run([c.compiler, "--run-ref", path, 1], env=c.env, success=False)
        check("worker reference execution exhausted its instruction limit" in err, err)


COUNT = """define i64 @count(i64 %x) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %j, %loop ]
  %j = add i64 %i, 1
  %c = icmp ult i64 %j, 5
  br i1 %c, label %loop, label %done
done:
  ret i64 %j
}
"""


def scheduling(c):
    # @short jumps backwards in the listing, but the graph is acyclic.
    source = "llo 1\n" + COUNT + """define i64 @short(i64 %x) {
entry:
  br label %go
done:
  ret i64 %x
go:
  br label %done
}
define kernel @count.each(write i64 %dst) {
  %absolute = add i64 %dst.base, %index
  %result = call i64 @count(i64 %absolute)
  store i64 %result to %dst
  ret void
}

define kernel @count.eachX(read i64 %src, write i64 %dst) {
  %left = load.offset i64 %src, -1
  %right = load.offset i64 %src, 1
  %sum = add i64 %left, %right
  %result = call i64 @count(i64 %sum)
  store i64 %result to %dst
  ret void
}

define llo @boot() {
  %s = spawn @count(i64 %pid) on all
  %q = spawn @short(i64 1) on all
  wait %q
  wait %s
  %a = alloc i64 4 across all
  %b = alloc i64 4 across all
  %j = launch @count.each(%a)
  wait %j
  %k = launch @count.eachX(%a, %b)
  wait %k
  release %a
  release %b
  ret void
}
"""
    image = c.build("scheduling", source)
    ir, _ = run([c.compiler, "--emit-llvm", image[0], 2, 0], env=c.env)
    spawn = [line for line in ir.splitlines() if "call void %spawn(" in line]
    check(len(spawn) == 2 and spawn[0].endswith("i64 1)") and spawn[1].endswith("i64 0)"), spawn)
    # Range and stencil commands put the scheduling cost before the input type.
    commands = [line for line in ir.splitlines() if line.startswith("@mem") and
                ("[i64 1," in line or "[i64 12," in line)]
    check(len(commands) == 2 and all(int(line.rsplit("i64 ", 2)[1].split(",")[0]) > 32
                                     for line in commands), commands)
    out, _, _ = c.launch(image, 2)
    check(rows(out) == {(r, r): [(1, 1), (0, 5)] for r in range(2)}, out)


def quoted_names(c):
    source = r"""llo 1
define i64 @plus(i64 %"input value") {
"entry block":
  %"next value" = call i64 @"add seven"(i64 %"input value")
  br label %"end; block[]"
"end; block[]":
  %"res,ult" = phi i64 [ %"next value", %"entry block" ]
  ret i64 %"res,ult"
}
define internal i64 @"add seven"(i64 %"x (in)") {
"entry; []":
  %"x [out]\22" = add i64 %"x (in)", 7
  ret i64 %"x [out]\22"
}
define llo @boot() {
  %job = spawn @plus(i64 5) on all
  wait %job
  ret void
}
"""
    out, _, _ = c.launch(c.build("quoted", source), 2)
    check(rows(out) == {(r, r): [(0, 12)] for r in range(2)}, out)


def metadata(c):
    plain = "llo 1\n" + COUNT + """define llo @boot() {
  %job = spawn @count(i64 5) on all
  wait %job
  ret void
}
"""
    tags = ", !dbg !10, !llvm.loop !0, !prof !2, !unpredictable !3, !annotation !4"
    marked = plain.replace("%x) {", "%x) !dbg !8 {").replace("label %done", "label %done" + tags)
    marked += """!0 = distinct !{!0, !1}
!1 = !{!"llvm.loop.mustprogress"}
!2 = !{!"branch_weights", i32 4, i32 1}
!3 = !{}
!4 = !{!"loop annotation"}
!llvm.dbg.cu = !{!5}
!llvm.module.flags = !{!6}
!5 = distinct !DICompileUnit(language: DW_LANG_C, file: !7, producer: "test", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug)
!6 = !{i32 2, !"Debug Info Version", i32 3}
!7 = !DIFile(filename: "count.c", directory: ".")
!8 = distinct !DISubprogram(name: "count", scope: !7, file: !7, line: 1, type: !9, scopeLine: 1, spFlags: DISPFlagDefinition, unit: !5)
!9 = !DISubroutineType(types: !3)
!10 = !DILocation(line: 2, column: 1, scope: !8)
"""
    out, _, capture = c.launch(c.build("marked", marked), 2)
    check(rows(out) == {(r, r): [(0, 5)] for r in range(2)}, out)
    # Removing the attachments must preserve the entire numeric image.
    path = c.root / "plain.llo"
    path.write_text(plain)
    run([c.compiler, "--check-traces", path, 2, capture, "--lifetime"], env=c.env)

    restricted = """llo 1
define internal i64 @helper(i64 %x) {
  ret i64 %x
}
define i64 @count(i64 %x) {
  %v = call i64 @helper(i64 %x), !range !0, !annotation !1
  ret i64 %v
}
define llo @boot() {
  %job = spawn @count(i64 5) on all
  wait %job
  ret void
}
!0 = !{i64 0, i64 10}
!1 = !{!"example"}
"""
    for tag in ("!range", "!unknown"):
        path.write_text(restricted.replace("!range", tag))
        out, _ = run([c.compiler, "--check", path, "--json"], success=False, env=c.env)
        diag, = json.loads(out)["diagnostics"]
        check("unsupported instruction metadata " + tag in diag["message"], diag)


def unrelated_shift(c):
    source = """llo 1
define i64 @shift(i64 %x) {
  %y = lshr i64 1, %x
  ret i64 %y
}
define double @g(i64 %x) {
  %d = uitofp i64 %x to double
  ret double %d
}
define llo @boot() {
  %t = spawn @g(i64 3) on all
  wait %t
  ret void
}
"""
    image = c.build("unrelated", source)
    out, _, _ = c.launch(image, 2)
    check(rows(out) == {(r, r): [(0, "f0x4008000000000000")] for r in range(2)}, out)
    for count in ("%x", "64"):
        image[0].write_text(source.replace("1, %x", "1, " + count).replace("spawn @g", "spawn @shift"))
        report, _ = run([c.compiler, "--check", image[0], "--json"], env=c.env, success=False)
        diag, = json.loads(report)["diagnostics"]
        check(diag["line"] == 3 and "lshr" in diag["message"], diag)


def shift_errors(c):
    path = c.root / "shifts.llo"
    for label in ("", "entry:\n"):
        for op in ("lshr", "shl", "ashr"):
            for count, reason in [("%n", "register"), ("64", "outside")]:
                bad = f"%b = {op} i64 110, {count}"
                worker = ("llo 1\ndefine i64 @pick(i64 %x) {\n" + label +
                          "%n = and i64 %x, 7\n%a = lshr i64 %x, 4\n" + bad +
                          "\n%c = shl i64 %a, 1\n%d = or i64 %b, %c\nret i64 %d\n}\n")
                for call in ["%j = spawn @pick(i64 %pid) on all",
                             "%x = alloc i64 3 across all\n%j = launch @each(%x)"]:
                    text = worker + """define kernel @each(write i64 %dst) {
  %i = add i64 %dst.base, %index
  %v = call i64 @pick(i64 %i)
  store i64 %v to %dst
  ret void
}
""" + "define llo @boot() {\n" + call + "\nwait %j\nret void\n}\n"
                    path.write_text(text)
                    out, _ = run([c.compiler, "--check", path, "--json"], env=c.env, success=False)
                    d, = json.loads(out)["diagnostics"]
                    site = text[:text.index("%j =")].count("\n") + 1
                    check(d["line"] == site or f"called on line {site}" in d["message"], d)
                    check(bad in d["message"] and reason in d["message"] and "%b" in d["names"], d)
                    check("literal" in d["suggestion"] and "0..63" in d["suggestion"], d)

    # Inlining a helper that returns a constant must not silently
    # turn a forbidden register count into a source literal.
    path.write_text("""llo 1
define i64 @count(double %x) {
  ret i64 3
}
define i64 @pick(double %x) {
  %n = call i64 @count(double %x)
  %b = lshr i64 110, %n
  ret i64 %b
}
define llo @boot() {
  %j = spawn @pick(double 1.0) on 0
  wait %j
  ret void
}
""")
    out, _ = run([c.compiler, "--check", path, "--json"], env=c.env, success=False)
    d, = json.loads(out)["diagnostics"]
    check("%b = lshr i64 110, %n" in d["message"] and "register" in d["message"], d)


def dialects(c):
    # Both signature types are i64. The double comparison selects the
    # LLVM worker parser even without an explicit block label.
    literal = """llo 1
define i64 @choose(i64 %x) {
  %p = fcmp ogt double 1.0, 0.0
  %r = select i1 %p, i64 %x, i64 0
  ret i64 %r
}
define llo @boot() {
  %j = spawn @choose(i64 5) on 0
  wait %j
  ret void
}
"""
    out, _, _ = c.launch(c.build("llvm-fcmp", literal), 1)
    check(rows(out) == {(0, 0): [(0, 5)]}, out)
    text = """llo 1
source_filename = "first
define llo @boot() {
}"
define i64 @legacy(i64 %x) {
  %flag.bit = icmp eq i64 %x, 255
  %flag = zext i1 %flag.bit to i64
  ret i64 %flag
}
define double @asDouble(i64 %x) {
  %d = uitofp i64 %x to double
  ret double %d
}
define i64 @narrow(i64 %x) {
  %byte = trunc i64 %x to i8
  %sign = icmp slt i8 %byte, 0
  %sx = sext i8 %byte to i64
  %zx = zext i8 %byte to i64
  %word = select i1 %sign, i64 %sx, i64 %zx
  %half = ashr i64 %word, 1
  ret i64 %half
}
define llo @boot() {
entry:
  %l = spawn @legacy(i64 255) on all
  wait %l
  %n = spawn @narrow(i64 255) on all
  wait %n
  %p = spawn @narrow(i64 258) on all
  wait %p
  %d = spawn @asDouble(i64 1) on all
  %field = wait %d
  %total.field, %total = reduce.fadd double %field on all
  print double %total.field
  ret void
}
"""
    out, _, _ = c.launch(c.build("dialects", text), 2)
    wanted = [(0, 1), (1, 2**64 - 1), (2, 1), (5, "f0x4000000000000000")]
    check(rows(out) == {(r, r): wanted for r in range(2)}, out)


def helpers(c):
    # A call before a loop and two calls on the back edge all change the
    # predecessor names seen by the same pair of phi nodes.
    source = """define i64 @f(i64 %x) {
entry:
  %first = call i64 @bump(i64 %x)
  br label %loop
loop:
  %v = phi i64 [ %first, %entry ], [ %next, %loop ]
  %i = phi i64 [ 2, %entry ], [ %j, %loop ]
  %t = call i64 @bump(i64 %v)
  %next = call i64 @bump(i64 %t)
  %j = sub i64 %i, 1
  %again = icmp ne i64 %j, 0
  br i1 %again, label %loop, label %done
done:
  ret i64 %next
}
define internal i64 @bump(i64 %x) #0 {
entry:
  %z = icmp eq i64 %x, 0
  br i1 %z, label %zero, label %other
zero:
  ret i64 10
other:
  %v = tail call fastcc i64 @inc(i64 %x)
  ret i64 %v
}
define internal fastcc i64 @inc(i64 %0) {
  %2 = add i64 %0, 1
  ret i64 %2
}
attributes #0 = { nounwind memory(none) }
define i32 @main() {
  %x = call i64 @f(i64 0)
  %y = trunc i64 %x to i32
  ret i32 %y
}
"""
    boot = "define llo @boot() {\n%t = spawn @f(i64 %pid) on all\nwait %t\nret void\n}\n"
    host = c.root / "helpers.ll"
    host.write_text(source)
    run([c.compiler, host, "-o", c.root / "host"], env=c.env)
    run([c.root / "host"], success=False, expected_exit=14)
    out, _, _ = c.launch(c.build("helpers", "llo 1\n" + source + boot), 3)
    check(rows(out) == {(0, 0): [(0, 14)], (1, 1): [(0, 6)], (2, 2): [(0, 7)]}, out)
    for candidate, problem in [
        (source.replace("nounwind", "noreturn"), "noreturn"),
        (source.replace("add i64 %0, 1", "call i64 @f(i64 %0)"), "recursive"),
        ("@state = global i64 0\n" + source.replace("  %2 =", "  store i64 %0, ptr @state\n  %2 ="),
         "side effects"),
        (source.replace("add i64 %0, 1", "add nsw i64 %0, 1"), "flags"),
    ]:
        host.write_text(candidate)
        run([c.compiler, "--check", host], env=c.env)
        host.write_text("llo 1\n" + candidate + boot)
        report, _ = run([c.compiler, "--check", host, "--json"], success=False, env=c.env)
        diag = json.loads(report)["diagnostics"][0]
        check(problem in diag["message"] and "cannot use @f" in diag["message"] and
              diag["line"] == len(candidate.splitlines()) + 3, diag)


def clang_workers(c, config, assembler):
    fixture = ROOT / "tests/fixtures/clang"
    boot = (fixture / "boot.llo").read_text().removeprefix("llo 1\n")
    # Use the host compiler as an independent unsigned-long oracle. The
    # pinned Linux CI toolchain contains the LLVM tools but not Clang.
    driver = c.root / "driver.c"
    driver.write_text(r"""#include <stdio.h>
extern unsigned long twice(unsigned long);
int main(void) {
  unsigned long xs[] = {0, 1, 2, 3, 4, 1UL << 63, ~0UL};
  for (unsigned i = 0; i < sizeof(xs) / sizeof(*xs); ++i)
    printf("%lu\n", twice(xs[i]));
}
""")
    cc = config.with_suffix(".llvm").read_text().splitlines()[1]
    oracle = c.root / "oracle"
    run([cc, "-O2", driver, fixture / "twice.c", "-o", oracle])
    values = list(map(int, run([oracle])[0].splitlines()))
    check(values == [0, 2, 4, 6, 8, 0, 2**64 - 2], values)
    wanted = {(pid % 3, pid): [(0, v)] for pid, v in enumerate(values[:5])}
    wanted[0, 0] += [(4, sum(values[:5])), (5, values[5]), (6, values[6])]
    sources = {"hand": "define i64 @twice(i64 %x) {\nentry:\n  %v = add i64 %x, %x\n  ret i64 %v\n}\n"}
    for target in ("macos", "linux", "macos-o0", "linux-o0"):
        sources[target] = (fixture / f"{target}.ll").read_text()
    clang = assembler.with_name("clang")
    if clang.exists():
        for level in (0, 2):
            sources[f"clang-o{level}"], _ = run(
                [clang, "-S", "-emit-llvm", f"-O{level}", fixture / "twice.c", "-o", "-"])

    tools = config.parent / "bin"
    captures = {}
    for name, source in sources.items():
        path = c.root / f"{name}.llo"
        path.write_text(source)
        run([c.compiler, "--check", path], env=c.env)
        path.write_text("llo 1\n" + source + boot)
        out, _ = run([c.compiler, "--run-ref", path, 3], env=c.env)
        check(rows(out) == wanted, (name, out))
        bc = path.with_suffix(".bc")
        run([tools / "llvos-as", path, "-o", bc], env=c.env)
        exe = path.with_suffix(".exe")
        run([c.compiler, bc, "-o", exe], env=c.env)
        out, _, captures[name] = c.launch((bc, exe), 3)
        check(rows(out) == wanted, (name, out))
    # The two producers differ in linkage and code generation preferences.
    # Their numeric image, including the program identity used for replay, must agree.
    for suffix in ("", "-o0"):
        run([c.compiler, "--check-traces", c.root / f"linux{suffix}.bc", 3,
             captures["macos" + suffix], "--lifetime"], env=c.env)
    run([c.compiler, "--check-traces", c.root / "hand.bc", 3, captures["linux-o0"], "--lifetime"],
        env=c.env)


def local_slot(c):
    path = c.root / "local.llo"
    boot = "define llo @boot() {\n  %g = spawn @entry(i64 %pid) on all\n  wait %g\n  ret void\n}\n"
    slot = "%p = alloca i64, align 16"
    store = "store i64 %x, ptr %p, align 8"
    load = "%y = load i64, ptr %p, align 4"
    local = f"""define internal i64 @copy(i64 %x) {{
  {slot}
  {store}
  {load}
  ret i64 %y
}}
define i64 @entry(i64 %x) {{
  %a = call i64 @copy(i64 %x)
  %b = call i64 @copy(i64 %a)
  ret i64 %b
}}
"""
    path.write_text("llo 1\n" + local + boot)
    out, _ = run([c.compiler, "--run-ref", path, 3], env=c.env)
    check(rows(out) == {(i, i): [(0, i)] for i in range(3)}, out)
    for old, new in [
        (store, ""), (store, load.replace("%y", "%early") + "\n  " + store),
        (store, store + "\n  " + store), (store, store.replace("%x", "5")),
        (slot, slot + "\n  %other = alloca i64, align 8"),
        (slot, slot.replace("i64,", "i64, i64 2,")),
        (slot, slot.replace("i64", "i32")), (slot, slot.replace("16", "4")),
        (load, load.replace("align 4", "align 32")),
        (load, load.replace("load", "load volatile")),
        (store, store.replace("store", "store volatile")),
        (load, "%y = load atomic i64, ptr %p seq_cst, align 8"),
        (store, "store atomic i64 %x, ptr %p seq_cst, align 8"),
        (load, "%q = getelementptr i64, ptr %p, i64 0\n  " + load.replace("%p", "%q")),
        (load, "%escaped = ptrtoint ptr %p to i64\n  " + load),
        (load, "br label %next\nnext:\n  " + load),
    ]:
        module = local.replace(old, new)
        path.write_text(module)
        check_report("accepted", path, env=c.env)
        path.write_text("llo 1\n" + module + boot)
        d, = check_report("rejected", path, env=c.env)
        check("@copy" in d["message"] and "@entry" in d["message"] and
              d["line"] == len(module.splitlines()) + 3, (new, d))


def clang_contracts(c):
    path = c.root / "contract.llo"
    boot = "define llo @boot() {\n  %g = spawn @entry(i64 %pid) on all\n  wait %g\n  ret void\n}\n"
    # The maximum value of x << 63 is exactly 2^63. llvm-dis prints both
    # endpoints below as negative numbers but the comparison is unsigned.
    high_bit = """define range(i64 0, -9223372036854775807) i64 @entry(i64 %x) {
  %r = shl i64 %x, 63
  ret i64 %r
}
"""
    path.write_text("llo 1\n" + high_bit + boot)
    out, _ = run([c.compiler, "--run-ref", path, 2], env=c.env)
    check(rows(out) == {(0, 0): [(0, 0)], (1, 1): [(0, 2**63)]}, out)
    path.write_text("llo 1\n" + high_bit.replace(str(2**63 - 1), str(2**63)) + boot)
    d, = check_report("rejected", path, env=c.env)
    check("range" in d["message"] and str(2**63) in d["message"] and d["line"] == 7, d)

    # The callee's return sites turn into phi inputs during inlining.
    # Check the promise on both paths, even if this run takes only one.
    source = """define i64 @entry(i64 %x) {
  %v = call i64 @helper(i64 %x)
  ret i64 %v
}
define internal noundef range(i64 0, -1) i64 @helper(i64 %x) #0 {
  %bit = icmp eq i64 %x, 0
  %even = shl i64 %x, 1
  br i1 %bit, label %a, label %b
a:
  ret i64 0
b:
  ret i64 %even
}
attributes #0 = { nounwind memory(none) "target-cpu"="generic" }
"""
    path.write_text("llo 1\n" + source + boot)
    out, _ = run([c.compiler, "--run-ref", path, 3], env=c.env)
    check(rows(out) == {(i, i): [(0, 2*i)] for i in range(3)}, out)
    for old, new, reason in [
        ("ret i64 0", "ret i64 -1", "range"),
        ("ret i64 %even", "ret i64 %x", "range"),
        ("shl i64 %x, 1", "shl i64 %x, 0", "range"),
        ("0, -1", "0, -2", "range"),
        ("0, -1", "1, 0", "range"),
        ("@helper(i64 %x) #0", "@helper(i64 range(i64 0, -1) %x) #0", "parameter"),
        ("shl i64", "shl nuw i64", "nuw"),
        ("shl i64", "shl nsw i64", "nsw"),
        ("memory(none)", "memory(read)", "memory"),
        ("nounwind", 'nounwind "unknown-worker-option"="apple-m1"', "unknown-worker-option"),
        ("nounwind", 'nounwind "no-trapping-math"="false"', "no-trapping-math"),
        ("%bit = icmp eq i64 %x, 0", "%bit = fcmp oeq double 0.0, 0.0", "target-cpu"),
    ]:
        module = source.replace(old, new)
        path.write_text(module)
        check_report("accepted", path, env=c.env)
        path.write_text("llo 1\n" + module + boot)
        d, = check_report("rejected", path, env=c.env)
        check(d["line"] == len(module.splitlines()) + 3 and "@entry" in d["message"] and
              reason in d["message"], (new, d))
        if reason == "range":
            check("@helper" in d["message"], d)


def compare_widths(c, assembler, cc):
    """Compare the same generated graphs with llc, Lean and native MPI."""
    rng = Random(287)
    widths = (1, 2, 3, 5, 7, 8, 9, 16, 17, 31, 32, 33, 47, 63, 64)
    definitions = ['@fmt = private constant [6 x i8] c"%llu\\0A\\00"\ndeclare i32 @printf(ptr, ...)']
    host = ["define i32 @main() {"]
    boot = ["define llo @boot() {"]
    for i, bits in enumerate(widths * 8):
        ty = f"i{bits}"
        op = rng.choice(("add", "sub", "mul", "and", "or", "xor"))
        pred = rng.choice(("eq", "ne", "ult", "ule", "uge", "ugt", "slt", "sle", "sge", "sgt"))
        shift = rng.choice(("ashr", "shl", "lshr"))
        x = rng.getrandbits(64)
        convert = f"trunc i64 %x to {ty}" if bits < 64 else "add i64 %x, 0"
        extend = f"{rng.choice(('sext', 'zext'))} {ty} %r to i64" if bits < 64 else "add i64 %r, 0"
        definitions.append(f"""define i64 @f{i}(i64 %x) {{
entry:
  %a = {convert}
  %b = {op} {ty} %a, {rng.getrandbits(bits)}
  %c = {shift} {ty} %b, {rng.randrange(bits)}
  %test = icmp {pred} {ty} %c, {rng.getrandbits(bits)}
  br i1 %test, label %yes, label %no
yes:
  %u = xor {ty} %c, %a
  br label %done
no:
  %v = add {ty} %b, %c
  br label %done
done:
  %r = phi {ty} [ %u, %yes ], [ %v, %no ]
  %z = {extend}
  ret i64 %z
}}""")
        host.extend([f"%x{i} = call i64 @f{i}(i64 {x})",
                     f"%p{i} = call i32 (ptr, ...) @printf(ptr @fmt, i64 %x{i})"])
        boot.extend([f"%t{i} = spawn @f{i}(i64 {x}) on all", f"wait %t{i}"])
    module = "\n".join(definitions + host + ["ret i32 0", "}", ""])
    file, obj, reference = (c.root / name for name in ("widths.ll", "widths.o", "reference"))
    file.write_text(module)
    run([assembler.with_name("llc"), "-filetype=obj", "-relocation-model=pic", file, "-o", obj])
    run([cc, obj, "-o", reference])
    expected = run([reference])
    run([c.compiler, file, "-o", c.root / "widths-host"], env=c.env)
    check(run([c.root / "widths-host"]) == expected, "generated host workers")
    results = list(enumerate(map(int, expected[0].splitlines())))
    check(len(results) == 120, results)
    image = c.build("widths", "llo 1\n" + module + "\n".join(boot + ["ret void", "}", ""]))
    for n in (1, 3):
        out, _, _ = c.launch(image, n)
        check(rows(out) == {(r, r): results for r in range(n)}, out)
    print("Matched 120 worker graphs at 15 integer widths with llc, host, Lean and MPI")


def main(launcher, config, assembler):
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        c = Campaign(root, launcher, config)
        clang_workers(c, config, assembler)
        local_slot(c)
        clang_contracts(c)
        old_adapter(c, config)
        worker_limit(c)
        scheduling(c)
        quoted_names(c)
        metadata(c)
        source = (ROOT / "examples/llvm-worker.llo").read_text()
        pure = root / "standalone.ll"
        pure.write_text(source.removeprefix("llo 1\n").split("define kernel ")[0])
        run([c.compiler, pure, "-o", root / "standalone"], env=c.env)
        run([root / "standalone"], success=False, expected_exit=10)
        image = c.build("triangular", source)
        for n in [1, 3, 5]:
            ir, _ = run([c.compiler, "--emit-llvm", image[0], n, 0], env=c.env)
            check("switch i64" in ir and "phi i64" in ir, ir)
            module = root / "worker.ll"
            module.write_text(ir)
            run([assembler, module, "--disable-output"])
            output, _, capture = c.launch(image, n)
            wanted = {(r, r): [(0, r * (r+1)//2)] for r in range(n)}
            wanted[0, 0].append((4, 20))
            check(rows(output) == wanted, output)
            if n == 1:
                for trace in capture.glob("rank-0.llv*"):
                    trace.write_text(trace.read_text().replace(" T1 ", " T7 "))
                _, err = run([c.compiler, "--check-traces", image[0], 1, capture, "--lifetime"],
                             env=c.env, success=False)
                check("Trace version" in err, err)
        # A definition may be accepted as LLVM and forbidden only in a worker call.
        boot = "define llo @boot() {\n%t = spawn @f(i64 0) on all\nwait %t\nret void\n}\n"
        for code in ["%y = add nsw i64 %x, 1", "%y = lshr i64 17, %x",
                     "%y = call i64 @unknown(i64 %x)", "store i64 %x, ptr @global\n%y = add i64 %x, 1"]:
            func = ("declare i64 @unknown(i64)\n@global = global i64 0\n"
                    "define i64 @f(i64 %x) {\n" + code + "\nret i64 %y\n}\n")
            pure.write_text(func)
            run([c.compiler, "--check", pure], env=c.env)
            pure.write_text("llo 1\n" + func + boot)
            report, _ = run([c.compiler, "--check", pure, "--json"], success=False, env=c.env)
            diag = json.loads(report)["diagnostics"][0]
            check("cannot use @f" in diag["message"] and diag["line"] == len(func.splitlines())+3, diag)
        pure.write_text("""llo 1
define i32 @g(i32 %a, i32 %b) { ret i32 %a }
define i64 @f(i64 %x) {
  %a = trunc i64 %x to i32
  %b = call i32 @g(i32 %a, i32 %a)
  %v = zext i32 %b to i64
  ret i64 %v
}
""" + boot)
        report, _ = run([c.compiler, "--check", pure, "--json"], env=c.env, success=False)
        d, = json.loads(report)["diagnostics"]
        check("@g" in d["message"] and "call i64 @g(i64 %x)" in d["suggestion"], d)
        # A standard @main function is still a worker if the boot entry is present.
        src = "llo 1\ndefine i64 @main(i64 %x) { ret i64 %x }\n" + boot.replace("@f", "@main")
        c.launch(c.build("entry", src), 2)
        unrelated_shift(c)
        shift_errors(c)
        dialects(c)
        helpers(c)
        compare_widths(c, assembler, config.with_suffix(".llvm").read_text().splitlines()[1])
    print("Checked host and worker reuse, CFG projection, forbidden effects, obsolete ABI rejection")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))
