"""Check the versioned --check contract without an MPI installation."""

import json
from pathlib import Path
import tempfile

from native import ROOT, check, run


CLI = ROOT / ".lake/build/bin/llvos"
ALLOC = "%a = alloc i64 8 across all"
SPAWN = "%g = spawn @identity(i64 %pid) on all"
FIELD = [SPAWN, "%v = wait %g"]


def boot(*lines):
    source = "\n".join(["llo 1", "system @s = ring 4", "define llo @boot() {", *lines, "ret void", "}"])
    if "launch @init(" in source:
        source += """
define kernel @init(write i64 %dst, i64 %v) {
  %x = call i64 @identity(i64 %v)
  store i64 %x to %dst
  ret void
}"""
    if "launch @pair(" in source:
        source += """
define kernel @pair(read i64 %src, write i64 %dst) {
  %a = load.offset i64 %src, -1
  %b = load.offset i64 %src, 1
  %sum = add i64 %a, %b
  %x = call i64 @identity(i64 %sum)
  store i64 %x to %dst
  ret void
}"""
    return source


def report(status, *args, env=None):
    ok = status == "accepted"
    out, err = run([CLI, "--check", *args, "--json"], env=env, success=ok, expected_exit=0 if ok else 1)
    check(not err and len(out.splitlines()) == 1, (out, err))
    obj = json.loads(out)
    check(obj["version"] == 1 and obj["status"] == status, obj)
    items = obj["diagnostics"]
    check(isinstance(items, list) and bool(items) != ok, obj)
    for d in items:
        check(isinstance(d["names"], list) and all(isinstance(n, str) and n.startswith("%") for n in d["names"]), d)
        check(isinstance(d["message"], str) and d["message"], d)
        if "suggestion" in d:
            check(d["suggestion"] and d["suggestion"] in d["message"], d)
        if "first" in d:
            check(d["first"] and d["first"] in d["suggestion"], d)
    return items


def reject(path, text):
    path.write_text(text, encoding="utf-8")
    return report("rejected", path)


def floating(path):
    def source(*lines, ty="float"):
        worker = f"define {ty} @fp({ty} %x) {{\nret {ty} %x\n}}\n"
        return boot(*lines).replace("define llo", worker + "define llo")

    def problem(text, line, hint, code="type-mismatch"):
        d, = reject(path, text)
        check((d["line"], d["code"]) == (line, code) and hint in d.get("suggestion", ""), d)

    for ty, digits, invalid in [
        ("float", 8, ("1.2.3", "1e-", "1_1", "-inf", "f0x1234567z", "f0x0000000000000000",
                    "1e-80", "3.5e38", "1e99999999999999999999")),
        ("double", 16, ("f0x00000000", "f0x10000000000000000", "-1e-400", "1e309")),
    ]:
        for literal in invalid:
            problem(source(f"%j = spawn @fp({ty} {literal}) on all", ty=ty),
                    7, f"{digits} hexadecimal digits", "invalid-number")
    # LLVM parses the pure part of a mixed module. Only functions used
    # from boot have to satisfy the distributed worker restrictions.
    for op in ("fadd double %x, 1.0", "add float %x, 1.0", "uitofp float %x to double",
               "fpext double %x to float", "fptrunc float %x to double"):
        d, = reject(path, source().replace("ret float %x", f"%v = {op}\nret float %x"))
        check((d["line"], d["code"]) == (4, "syntax") and op in d["message"], d)
    for op in ["fptoui float %x to i64", *(f"fadd {flag} float %x, %x" for flag in
                                           ("reassoc", "contract", "fast"))]:
        used = source("%j = spawn @fp(float 0.0) on all", "wait %j")
        d, = reject(path, used.replace("ret float %x", f"%v = {op}\nret float %x"))
        check("fp" in d["message"] and d["line"] in (4, 8), d)
    problem(source("%j = spawn @fp(float %pid) on all"), 7, "uitofp")
    xs = ["%j = spawn @fp(float 0.1) on all", "%xs = wait %j"]
    for op, hint in [("print double %xs", "print float %xs"), ("%s = reduce.add i64 %xs", "reduce.fadd float"),
                     ("%e = iexchange double %xs to next", "iexchange float"), ("%r = field.add double %xs, %xs", "fpext"),
                     ("%k = spawn @identity(i64 %xs) on all", "i64"), ("%a = alloc f16 8 across all", "float")]:
        problem(source(*xs, op), 9, hint)
    problem(source(*xs, ALLOC, "shard.fill i64 %xs to %a"), 10, "i64")
    problem(source(*xs, ALLOC, "%w = borrow.window add %a on all", "window.add i64 %xs to %w"), 11, "i64")
    problem(boot(*FIELD, "%x = field.mul i64 %v, %v"), 6, "uitofp")
    region = "%x = alloc float 4 across all"
    for op in ["%w = borrow.window write %x on 0", "%s = shard.sum i64 %x"]:
        problem(source(region, op), 8, "window.load")
    problem(source(region, "%w = borrow.window read %x on 0", "%v = window.load float %w"),
            9, "count 1", "invalid-range")
    for op, hint in [("%s = window.load double %w", "window.load float"),
                     ("%s = reduce.add i64 %w", "reduce.fadd float")]:
        problem(source(region, "%w = borrow.window read %x from 1 count 1 on 0", op), 9, hint)

    # Check the proposed repairs, including the exact comparison operands.
    window = "%w = borrow.window read %x on 0"
    fixes = [
        (source(region, window, "%s = reduce.add i64 %w", "close %w", "release %x"),
         "reduce.fadd float %w", "reduce.add i64 %w", "reduce.fadd float %w"),
        (source(region, "%s = shard.sum float %x", "release %x"), "reduce.fadd float %w",
         "%s = shard.sum float %x", window + "\n%s = reduce.fadd float %w\nclose %w"),
        (source(*xs, "print double %xs"), "print float %xs", "print double", "print float"),
    ]
    for text, hint, old, new in fixes:
        d, = reject(path, text)
        check(hint in d.get("suggestion", ""), d)
        path.write_text(text.replace(old, new))
        report("accepted", path)


def control_errors(path):
    branch = "br i1 %a, label %yes, label %done"
    arms = ["yes:", "br label %done", "done:"]
    for lines, number, token in [
        (["entry:", "ret void", "lost:"], 5, "%lost"),
        (["%m = alloc.local i64 2", "release %m", "%x = local.load i64 %m, 1"], 5, "%m"),
        (["%m = alloc.local i64 2", "%x = local.load i64 %m, 2"], 4, "%m"),
        (["%a = icmp eq i64 %size, 1", branch, "yes:", "%m = alloc.local i64 2",
          "br label %done", "done:"], 6, "%m"),
        (["%a = fcmp olt double %s, 1.0", branch, *arms], 3, "fcmp"),
    ]:
        d, = reject(path, boot(*lines))
        check(d["line"] == number + 1 and token in d["message"], d)
    repeated = """llo 1
protocol %pick = choice i1 from 0 to all
define llo @boot() {
  %owner = icmp eq i64 %rank, 0
  br i1 %owner, label %yes, label %no
yes:
  %s = decide i1 true, %pick
  br label %join
no:
  %r = receive i1 %pick
  br label %join
join:
  br i1 %owner, label %again, label %other
again:
  %t = decide i1 true, %pick
  br label %done
other:
  %u = receive i1 %pick
  br label %done
done:
  ret void
}
"""
    d, = reject(path, repeated)
    check(d["line"] in (15, 18) and "reuses" in d["message"], d)
    for lines, name, kind, hint in [
        ([*FIELD, "%s = reduce.add i64 %v", "%a = icmp ult i64 %s, 5", branch, *arms],
         "%s", "field", "reduce.add i64 %v on all"),
        (["%a = sub i64 %size, 1", branch, *arms], "%a", "i64", "icmp ne i64 %a"),
        (["%a = add i64 %size, 1", "print i64 %a"], "%a", "register", "spawn @identity(i64 %a)"),
    ]:
        d, = reject(path, boot(*lines))
        check(name in d["names"] and kind in d["message"] and hint in d["suggestion"], d)
        _, err = run([CLI, "--check", path], success=False)
        check(d["suggestion"] in err and "LLVOS.SSA" not in err, err)


def cases(path):
    # Keep the identification tests independent of the wording tested by Lake.
    for code, line, text in [
        ("syntax", 1, "system @s = flat\n"),
        ("syntax", 2, "llo 1\ndefine llo @boot() {\nret void"),
        ("syntax", 4, "llo 1\ndefine llo @boot() {\n; no return\n}"),
        ("syntax", 1, "define i64 @f(i64 %x) {\n}"),
        ("invalid-identifier", 3, boot("%1 = alloc i64 4 across all")),
        ("invalid-number", 3, boot("%a = alloc i64 -1 across all")),
        ("invalid-number", 3, boot("%a = alloc i64 1_0 across all", "release %a")),
        ("duplicate-name", 4, boot(ALLOC, ALLOC)),
        ("unknown-worker", 3, boot("%g = spawn @missing(i64 0) on 0")),
        ("unknown-instruction", 3, boot('%g = sp"awn @identity(i64 1) on all')),
        ("malformed-instruction", 3, boot("print %v")),
        ("syntax", 4, boot(ALLOC, "%j = launch @init(i64 %v) write %a")),
        ("invalid-target", 3, boot("%g = spawn @identity(i64 0) on 4")),
        ("invalid-reference", 4, boot("; comment", "print i64 %v", "wait %bad")),
        ("consumed-name", 5, boot(ALLOC, "%l, %r = split %a at 1", "release %a")),
        ("unknown-ticket", 4, boot(SPAWN, "wait %gg")),
        ("already-waited", 5, boot(*FIELD, "wait %g")),
        ("target-mismatch", 5, boot("%g = spawn @identity(i64 0) on 1", "%v = wait %g",
                                    "%h = spawn @identity(i64 %v) on 0")),
        ("window-right", 5, boot(ALLOC, "%w = borrow.window add %a on 1", "%s = reduce.add i64 %w")),
        ("window-mode", 4, boot(ALLOC, "%w = borrow.window read %a on all")),
        ("invalid-range", 4, boot(ALLOC, "%l, %r = split %a at 8")),
        ("resource-state", 6, boot(*FIELD, "release %v", "print i64 %v")),
    ]:
        d, = reject(path, text)
        check((d["code"], d["line"]) == (code, line + int(text.startswith("llo 1\nsystem"))) and "first" not in d, (text, d))

    for k in [8, 9, 2**60 - 1, 2**60, "1_0"]:
        code = "invalid-number" if k in [2**60, "1_0"] else "invalid-range"
        for op in [f"%l, %r = split %a at {k}",
                   f"%w = borrow.window read %a from {k} count 1 on 0",
                   f"%w = borrow.window read %a from 1 count {k} on 0"]:
            d, = reject(path, boot(ALLOC, op))
            check((d["code"], d["line"]) == (code, 5), d)

    # Locate the first nonuniform input even after a valid dynamic launch.
    for entry in ([], ["entry:"]):
        for arg in ("%rank", "%local"):
            text = boot(*entry, ALLOC, "%j = launch @init(%a, %size)", "wait %j",
                        "%local = add i64 %rank, 1", f"%k = launch @init(%a, {arg})",
                        "wait %k", "release %a")
            d, = reject(path, text + "\n; trailing comment\n")
            check("rank-dependent worker input" in d["message"] and
                  "%k = launch" in text.splitlines()[d["line"] - 1], d)

    for op in ["shard.fill i64 3 to %a", "print i64 3", "%s = field.add i64 %v, 1"]:
        d, = reject(path, boot(ALLOC, *FIELD, op))
        check((d["code"], d["names"]) == ("invalid-reference", []), d)

    d, = reject(path, boot(SPAWN, "%s = reduce.add i64 %g"))
    check("pending ticket" in d["message"] and "= wait %g" in d["suggestion"], d)
    d, = reject(path, boot(ALLOC, "%j = launch @init(%a, 1)", "print i64 %j"))
    check("wait %j" in d["suggestion"] and "= wait" not in d["suggestion"], d)
    d, = reject(path, boot("print i64 %unknown"))
    check(d["message"] == "expected a live field, got %unknown", d)
    for op in ["wait %w", "print i64 %w", "release %w", "close %w",
               "%s = reduce.add i64 %w", "window.put i64 1 to %w", "window.add i64 1 to %w"]:
        d, = reject(path, boot(ALLOC, "%w = borrow.window read %a on 0", "close %w", op))
        check(d["code"] == "consumed-name" and "%w was closed on line 6" in d["message"], d)
        check(("open window" in d["message"]) == ("window." in op or op == "close %w"), d)

    epoch = [ALLOC, "%d = borrow.window add %a from 0 count 4 on 0",
             "%e = borrow.window add %a from 4 count 4 on 1"]
    read = "%w = borrow.window read %a from 0 count 4 on 1"
    d, = reject(path, boot(*epoch, "close %d", read))
    check((d["code"], d["line"], d["names"], d["first"]) ==
          ("uncommitted-epoch", 8, ["%e"], "close %e"), d)
    d, = reject(path, boot(*epoch, "%f = borrow.window add %a on 2",
                           "%b = alloc i64 8 across all", "%other = borrow.window add %b on 0",
                           "close %d", read))
    check(set(d["names"]) == {"%e", "%f"} and "first" not in d, d)
    items = reject(path, boot(*epoch, "close %d"))
    deferred, = [d for d in items if d["code"] == "uncommitted-epoch"]
    check((deferred["line"], deferred["names"], deferred["first"]) ==
          (5, ["%d", "%e"], "close %e"), items)

    # A stencil reserves both regions at the same line. The user can
    # return both loans with one wait on the public job.
    stencil = [ALLOC, "%b = alloc i64 8 across all", "%j = launch @pair(%a, %b)"]
    items = reject(path, boot(*stencil))
    check([(d["line"], d["names"], d.get("first")) for d in items] ==
          [(6, ["%j"], "wait %j"), (5, ["%b"], None), (4, ["%a"], None)], items)
    d, = reject(path, boot(*stencil, "release %a"))
    check((d["code"], d["names"], d["first"]) == ("loan-conflict", ["%j"], "wait %j"), d)

    d, = reject(path, boot(ALLOC, "%j = launch @init(%a, 1)", read))
    check((d["code"], d["line"], d["names"], d["first"]) ==
          ("loan-conflict", 6, ["%j"], "wait %j"), d)
    out, err = run([CLI, "--check", path], success=False, expected_exit=1)
    check(not out and err == f"llvos: {path}: line 6: {d['message']}\n", (out, err))

    items = reject(path, boot(ALLOC, "%b = alloc i64 8 across all",
                              "%w = borrow.window read %b on 0", SPAWN))
    check(sorted((d["line"], d["code"], d["names"], d.get("first")) for d in items) == [
        (4, "unreleased-allocation", ["%a"], "release %a"),
        (5, "unreleased-allocation", ["%b"], None),
        (6, "unclosed-window", ["%w"], "close %w"),
        (7, "unjoined-operation", ["%g"], "wait %g"),
    ], items)
    out, err = run([CLI, "--check", path], success=False, expected_exit=1)
    check(not out and err == f"llvos: {path}: line 7: {items[0]['message']}\n", (out, err))

    # All four tickets refer to the single source line, even after expansion.
    grid = boot(*FIELD, "%n, %s, %w, %e = iexchange i64 %v to neighbors").replace("ring 4", "grid 2 2")
    items = reject(path, grid)
    tickets = [d for d in items if d["code"] == "unjoined-operation"]
    check(sorted((d["line"], d["first"]) for d in tickets) ==
          [(6, "wait %" + name) for name in "ensw"], items)
    field, = [d for d in items if d["code"] == "loan-conflict"]
    check(field["line"] == 5 and field["names"][0] == "%v" and "first" not in field, items)

    path.write_text(boot(*FIELD, "print i64 %v"), encoding="utf-8")
    report("accepted", path)
    out, err = run([CLI, "--check", path])
    check(out == f"{path}: OK\n" and not err, (out, err))


def parameters(path):
    src = boot("%a = alloc i64 %length across all", "release %a").replace("@boot()", "@boot(i64 %length)")
    path.write_text(src)
    text, _ = run([CLI, "--check", path])
    check("structure only" in text and "unbound i64 %length" in text, text)
    text, _ = run([CLI, "--check", path, "--json"])
    check(json.loads(text)["unbound"] == [{"name": "length", "type": "i64"}], text)
    for n in (1, 2**60 - 1):
        text, _ = run([CLI, "--check", path, "--json", f"--llvos-arg=length={n}"])
        check(json.loads(text) == {"version": 1, "status": "accepted", "diagnostics": []}, text)
    for key, value, reason in [
            ("N", "5", "invalid-argument"), ("length", "", "invalid-number"),
            ("length", "-1", "invalid-number"), ("length", "+1", "invalid-number"),
            ("length", "1.0", "invalid-number"), ("length", "0x10", "invalid-number"),
            ("length", "0", "invalid-range"), ("length", str(2**60), "invalid-range"),
            ("length", str(2**128 + 1), "invalid-range")]:
        d, = report("rejected", path, f"--llvos-arg={key}={value}")
        check(d["code"] == reason and "--llvos-arg=length=" in d["suggestion"], d)
    d, = report("rejected", path, "--llvos-arg=length=5", "--llvos-arg=length=5")
    check(d["code"] == "duplicate-name", d)
    for old, new, line, reason in [
            ("i64 %length)", "f16 %length)", 2, "type-mismatch"),
            ("i64 %length)", "double %length)", 3, "type-mismatch"),
            ("%length)", "%length, i64 %length)", 2, "duplicate-name"),
            ("%length)", "%length, i64 %other,)", 2, "syntax"),
            ("%length)", "%size)", 2, "duplicate-name"),
            ("%length)", "%1)", 2, "invalid-identifier"),
            ("i64 %length)", ")", 3, "invalid-reference"),
            ("%length across", "%other across", 3, "invalid-reference"),
            ("alloc i64", "alloc.shared i64", 3, "invalid-argument"),
            ("release %a", "%length = add i64 1, 2\nrelease %a", 4, "duplicate-name"),
            ("release %a", "%x = add i32 %length, 1\nrelease %a", 4, "type-mismatch"),
            ("release %a", "%w = borrow.window read %a from 0 count %length on 0", 4, "invalid-number")]:
        d, = reject(path, src.replace(old, new))
        check((d["line"], d["code"]) == (line + 1, reason), (old, new, d))
    path.write_text(boot(ALLOC, "release %a"))
    d, = report("rejected", path, "--llvos-arg=N=8")
    check(d["code"] == "invalid-argument", d)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        file = Path(directory) / 'input "1".llo'
        for code, args in [("input-error", [file]), ("usage-error", []),
                           ("usage-error", ["--json"]), ("usage-error", [file, "extra"])]:
            error, = report("error", *args)
            check((error["code"], error["line"], error["names"]) == (code, None, []), error)
            if args and args[0] == file:
                out, err = run([CLI, "--check", *args], success=False, expected_exit=1)
                check(not out and err == f"llvos: {error['message']}\n", (out, err))
        for args in [["--chekc"], ["--check"], ["--chekc", "-o", "out"]]:
            out, err = run([CLI, *args], cwd=directory, success=False, expected_exit=1)
            check(not out and args[0] in err.splitlines()[0] and "llvos FILE.llo" in err, err)
        control_errors(file)
        cases(file)
        floating(file)
        parameters(file)
    print("Verified --check JSON, source locations, repair hints and plain output")
