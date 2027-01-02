"""Public LLO 1 diagnostics, input kinds and source positions before MPI starts."""

import json
from pathlib import Path
import tempfile

from support import ROOT, check, run

CLI = ROOT / ".lake/build/bin/llvos"
SAMPLE = (ROOT / "examples/llo1-step.llo").read_text()


def report(status, *args):
    out, err = run([CLI, "--check", *args, "--json"], success=status == "accepted",
                   expected_exit=int(status != "accepted"))
    check(not err and len(out.splitlines()) == 1, (out, err))
    obj = json.loads(out)
    check(obj["version"] == 1 and obj["status"] == status, obj)
    check(bool(obj["diagnostics"]) == (status != "accepted"), obj)
    for item in obj["diagnostics"]:
        check(item["message"] and all(n.startswith("%") for n in item["names"]), item)
        if "suggestion" in item:
            check(item["suggestion"] in item["message"], item)
    return obj


def kernel_hints(path):
    scale = (ROOT / "examples/llo1-scale.llo").read_text()
    launch = "launch @scale(%out, 0.125)"
    sqrt = "call double @llvm.sqrt.f64(double %i)"
    select = "select i1 %c, double 0.0, double %x"
    for valid, invalid, hint in [
        (launch, "launch @scale(%out, %index, 0.125)", launch),
        (launch, "launch @scale(f64 %index, f64 0.125) write %out", launch),
        (sqrt, "call f64 @llvm.sqrt.f64(f64 %i)", "Use double"),
        (sqrt, "call float @llvm.sqrt.f64(double %i)", sqrt),
        (select, "select i1 %c, f64 0.0, f64 %x", "Use double"),
        (select, "select i1 %c, float 0.0, double %x", select),
    ]:
        source = scale.replace(valid, invalid)
        path.write_text(source)
        d, = report("rejected", path)["diagnostics"]
        check(invalid in source.splitlines()[d["line"] - 1] and hint in d["suggestion"], d)
        if valid == launch:
            check("%index" in d["names"] and "kernel" in d["suggestion"], d)
        path.write_text(source.replace(invalid, valid))
        report("accepted", path)
    path.write_text(scale.replace("double", "float").replace(".f64", ".f32"))
    report("accepted", path)
    path.write_text(path.read_text().replace("float", "f32"))
    d, = report("rejected", path)["diagnostics"]
    check("Use float" in d["suggestion"], d)


def exercise(path):
    kernel_hints(path)
    shifts = """llo 1
define i64 @halve(i64 %v, i64 %n) {
  %a = lshr i64 %v, %n
  ret i64 %a
}
define kernel @update(&mut [i64] %data, i64 %n) {
  %b = shl i64 %index, %n
  %z = call i64 @halve(i64 %b, i64 %n)
  ret i64 %z
}
define llo @run(i64 %n, &mut [i64] %data) system %size {
  %c = ashr i64 %n, %n
  %t = launch @update(%data, %n)
  wait %t
  ret i64 %c
}
"""
    path.write_text(shifts)
    report("accepted", path)
    for op, src in [("lshr", "%v"), ("shl", "%index"), ("ashr", "%n")]:
        line = next(i for i, s in enumerate(shifts.splitlines(), 1) if f"= {op} " in s)
        path.write_text(shifts.replace(f"{op} i64 {src}, %n", f"{op} i64 {src}, 64"))
        d, = report("rejected", path)["diagnostics"]
        check(d["line"] == line and src in d["names"] and op in d["message"] and
              "LLVOS.SSA." not in d["message"] and "0 through 63" in d["suggestion"], d)
    path.write_text(shifts.replace("i64 @halve(i64 %v, i64 %n)", "i64 @halve(i64 %v, i32 %n)"))
    d, = report("rejected", path)["diagnostics"]
    check(d["line"] == 3 and "%n" in d["names"] and "lshr" in d["message"] and
          "LLVOS.SSA." not in d["message"] and "i64 shift count" in d["suggestion"], d)
    path.unlink()
    hint = "--llvos-arg=NAME=VALUE"
    for options in [["--llvos-arg"], ["--llvos-arg", "N=512"]]:
        d, = report("error", path, *options)["diagnostics"]
        check(d["code"] == "usage-error" and hint in d["suggestion"], d)
        for args in [["--check", path], ["--run-ref", path, 2]]:
            _, err = run([CLI, *args, *options], success=False, expected_exit=1)
            check(hint in err, err)
    for code, args in [("input-error", [path]), ("usage-error", []),
                       ("usage-error", ["--json"]), ("usage-error", [path, "extra"])]:
        error, = report("error", *args)["diagnostics"]
        check((error["code"], error["line"], error["names"]) == (code, None, []), error)
    for args in [["--chekc"], ["--check"], ["--chekc", "-o", "out"]]:
        out, err = run([CLI, *args], cwd=path.parent, success=False, expected_exit=1)
        check(not out and args[0] in err.splitlines()[0] and "llvos FILE.llo" in err, err)
    for old, new, expected, named, target in [
        ("wait %t", "wait %t\n  wait %t", "already-waited", "%t", "wait %t"),
        ("wait %t", "wait %missing", "unknown-ticket", "%missing", "wait %missing"),
        ("wait %t", "%z = load i64 %x, 0", "loan-conflict", "%x", "%z = load"),
        ("wait %t", "%u = launch @step(%x)", "loan-conflict", "%x", "%u = launch"),
        ("release %x", "", "unreleased-allocation", "%r", "ret i64 %r"),
        ("alloc i64 4", "alloc i64 0", "invalid-range", "%x", "alloc i64 0"),
        ("ret i64 %v", "ret i32 %v", "type-mismatch", "%v", "ret i32 %v"),
        ("add i64 %index, 1", "udiv i64 %index, 0", "invalid-range", "%v", "udiv"),
    ]:
        text = SAMPLE.replace(old, new)
        path.write_text(text)
        item, = report("rejected", path)["diagnostics"]
        line = max(i for i, s in enumerate(text.splitlines(), 1) if target in s)
        check((item["line"], item["code"]) == (line, expected) and named in item["names"], item)
        out, err = run([CLI, "--check", path], success=False, expected_exit=1)
        check(not out and f"line {line}: {item['message']}" in err, (err, item))
    path.write_text(SAMPLE)
    check("unbound" not in report("accepted", path), path)
    path.write_text(SAMPLE.replace("@run() system 2", "@run(i64 %P) system %P"))
    expected = [{"name": "P", "type": "i64", "access": "scalar"}]
    check(report("accepted", path)["unbound"] == expected, path)
    check("unbound" not in report("accepted", path, "--llvos-arg=P=8"), path)
    for args in [["P=1", "P=2"], ["P=0"], ["P=2147483648"], ["bad=1"], ["P=1_0"]]:
        diag, = report("rejected", path, *("--llvos-arg=" + v for v in args))["diagnostics"]
        check(diag["code"] == "invalid-argument", diag)
    # There is no compatibility fallback for distributed syntax.
    for old in ["define llo @boot() {\n  ret void\n}\n",
                "system @s = ring 4\ndefine llo @boot() {\n  ret void\n}\n",
                SAMPLE.replace("llo 1", "llo 2"), SAMPLE.replace("system 2", "system grid 2"),
                SAMPLE.replace("alloc i64 4", "alloc i64 4 across all")]:
        path.write_text(old)
        report("rejected", path)
        for cmd in [["--run-ref", path, 1], ["--emit-llvm", path, 1, 0], [path, "-o", path.parent / "out"]]:
            run([CLI, *cmd], success=False, expected_exit=1)
    for op in ["%f = spawn @f(i64 1) on all", "%w = borrow.window read %x on 0",
               "%x = alloc.local i64 4", "local.store i64 1", "print i64 1",
               "close %x", "%g = iexchange i64 %x to next", "%t = field.add %x, %x",
               "%v = load.neighbor i64 %x, 1", "%z = add i64 %nodes, 1"]:
        path.write_text(SAMPLE.replace("wait %t", op))
        report("rejected", path)
    # No alternate command may re-enter a retired source parser.
    path.write_text("define llo @boot() {\n  ret void\n}\n")
    help_text, _ = run([CLI, "--help"])
    output = path.with_suffix(".out")
    for cmd, rest in [
        ("--emit-windows", [1, 0]), ("--emit-protocol", [1, 0]),
        ("--check-traces", [1, 0]), ("--check-window-trace", [1, 0]),
        ("--emit-device-llvm", []), ("--emit-device-plan", [1, 0]),
        ("--check-device-trace", [1, 0, "trace.json"]),
        ("--emit-ptx", ["-o", output]), ("--emit-tile", ["-o", output]),
    ]:
        _, err = run([CLI, cmd, path, *rest], success=False, expected_exit=1)
        check(cmd not in help_text and "llvos FILE.llo" in err and not output.exists(), (cmd, err))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory) / 'input "1".llo')
    print("Checked LLO 1 source locations, structured errors, arguments and retired spellings")
