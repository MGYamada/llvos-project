"""Direct source execution, LLVM helper linkage and collective input rejection."""
import sys
import tempfile

from llo1 import ROOT, invoke
from llo1_runner import Runner

BROADCAST, LOCAL = "--llvos-broadcast", "--llvos-per-rank"


def test(t):
    lli = t.tools / "llvos-lli"
    source = ROOT / "examples/llo1-step.llo"
    sample = source.read_text()
    renamed = t.work / "renamed.ll"
    renamed.write_text(sample)
    generated = t.work / "generated.ll"
    generated.write_text(invoke(t.cli, "--emit-llo-ir", source))
    bc = generated.with_suffix(".bc")
    invoke(t.llvm / "llvm-as", generated, "-o", bc)
    disguised = t.work / "generated.llo"
    disguised.write_text(generated.read_text())
    missing = t.work / "missing.llo"
    other = t.work / "other.llo"
    other.write_text(sample.replace("add i64 %index, 1", "add i64 %index, 2"))

    def launch(*args, **opts):
        return invoke(t.mpi, "-n", 3, lli, *args, **opts)

    def mixed(root, peers, **opts):
        return invoke(t.mpi, "-n", 1, lli, *root, ":", "-n", 2, lli, *peers, **opts)

    assert launch(source) == "4"
    for flags in ([], [BROADCAST], [LOCAL]):
        launch(*flags, "--llvos-arg", "N=512", source, error="--llvos-arg=NAME=VALUE")
        launch(*flags, source, "--llvos-arg", "N=512", error="--llvos-arg=NAME=VALUE")
    mixed([LOCAL, source], [LOCAL, "--llvos-arg", "N=512", source], error="--llvos-arg=NAME=VALUE")
    launch(source, "input.dat", error="unexpected argument 'input.dat'")
    assert launch(BROADCAST, "-", stdin=sample) == "4"
    assert mixed([BROADCAST, source], [BROADCAST, missing]) == "4"
    mixed([LOCAL, source], [LOCAL, missing], error="cannot open .llo source")
    mixed([LOCAL, source], [LOCAL, other], error="inconsistent inputs across ranks")
    mixed([BROADCAST, source], [LOCAL, source], error="inconsistent input modes")
    mixed([BROADCAST, missing], [BROADCAST, source], error="cannot open .llo source")
    mixed([BROADCAST, source], [BROADCAST, source, "--bogus"], error="invalid launch argument")
    mixed([LOCAL, source], [LOCAL, source, "--entry=other"], error="inconsistent entry")
    launch(LOCAL, "-", error="requires --llvos-broadcast")
    launch(BROADCAST, LOCAL, source, error="choose one MPI input mode")
    for mode in (BROADCAST, LOCAL):
        assert launch(mode, source, "-O0", placement="2,0") == "4"
        for invalid in [renamed, generated, bc]:
            launch(mode, invalid, error="must be a .llo file")
        launch(mode, disguised, error="expected 'llo 1'")
    multi = t.work / "multi.llo"
    multi.write_text(sample + "\ndefine llo @n(i64 %P) system %P {\n  ret i64 %P, i64 %size\n}\n")
    for mode in (BROADCAST, LOCAL):
        launch(mode, multi, error="select one entry")
        assert invoke(t.mpi, "-n", 4, lli, mode, "--entry=n", multi, "--llvos-arg=P=8",
                      placement="0,1,2,3,0,1,2,3") == "8 4"
    # One source uses two LLVM files. The transitive, private function must
    # be verified, consume the caller's budget and survive Image distribution.
    calc = sample.replace("add i64 %index, 1", "call i64 @outer(i64 %index)")
    a = t.work / "outer.ll"
    b = t.work / "inner.ll"
    blob = t.work / "inner.bc"
    a.write_text("""declare i64 @inner(i64)
define i64 @outer(i64 %x) {
  %y = call i64 @inner(i64 %x)
  %z = add i64 %y, 1
  ret i64 %z
}
""")
    b.write_text("""define private i64 @twice(i64 %x) {
  %v = mul i64 %x, 2
  ret i64 %v
}
define i64 @inner(i64 %x) {
  %r = call i64 @twice(i64 %x)
  ret i64 %r
}
""")
    invoke(t.llvm / "llvm-as", b, "-o", blob)

    def links(*paths):
        return [f"--link-llvm={p}" for p in paths]

    expected = t.compile(calc, "calls", links(a, b)).read_bytes()
    for i, pair in enumerate([(blob, a), (a, blob), (b, a)]):
        assert t.compile(calc, f"pair{i}", links(*pair)).read_bytes() == expected
    t.compare("7", flags=["--kernel-limit=4"])
    t.compare("", flags=["--kernel-limit=3"], error="execution limit exceeded")
    for mode in (BROADCAST, LOCAL):
        assert launch(mode, t.file, *links(a, blob)) == "7"
    assert mixed([BROADCAST, t.file, *links(a, b)], [BROADCAST, missing, *links(missing, missing)]) == "7"
    for module in (generated, bc):
        for paths in ((a, module), (module, a)):
            invoke(t.cli, "--check", source, *links(*paths), error="expected")
    bad = t.work / "bad.ll"
    for code, error in [
            ('define i64 @other(i64 %x) "llvos.entry" { ret i64 %x }', "reserved LLVOS attribute"),
            ('define i64 @other(i64 "llvos.borrow"="read" %x) { ret i64 %x }', "reserved LLVOS attribute"),
            ("declare ptr @llvos.launch(ptr)", "reserved symbol"),
            ("define i64 @llvos_entry_v1_1() { ret i64 1 }", "reserved symbol"),
            ("define i64 @__llvos_program() { ret i64 1 }", "reserved symbol"),
            ("define fastcc i64 @inner(i64 %x) { ret i64 %x }", "calling convention"),
            ("define i32 @inner(i32 %x) { ret i32 %x }", "type mismatch"),
            ("define i64 @outer(i64 %x) { ret i64 %x }", "duplicate definition"),
            ("define i64 @inner(i64 %x) { %y = add nsw i64 %x, 4\n ret i64 %y }", "unsupported"),
            ("define i64 @inner(i64 %x) { %y = ptrtoint ptr null to i64\n ret i64 %y }", "unsupported")]:
        bad.write_text(code + "\n")
        for paths in [(a, bad), (bad, a)]:
            invoke(t.cli, "--check", t.file, *links(*paths), error=error)
        launch(BROADCAST, t.file, *links(a, bad), error=error)
    invoke(t.cli, "--check", t.file, *links(a), error="unresolved i64 function")
    invoke(t.cli, "--check", t.file, *links(t.file), error="expected a .ll or .bc")
    t.file.write_text(calc.replace("@outer", "@twice"))
    invoke(t.cli, "--check", t.file, *links(b), error="unresolved i64 function")
    trace = t.work / "calls.json"
    t.file.write_text(calc)
    assert launch(BROADCAST, t.file, *links(blob, a), f"--trace={trace}") == "7"
    assert invoke(t.mpi, "-n", 3, t.runner, t.image, f"--replay={trace}") == "7"
    assert launch(LOCAL, t.file, *links(a, b), f"--replay={trace}") == "7"
    for linkage in ("internal", "private", "external"):
        t.compile(calc + f"\ndefine {linkage} i64 @outer(i64 %x) {{\n  ret i64 %x\n}}\n")
        t.compare("3")

    # LLVM may suffix private symbols in link order. Keep the Image and
    # logical Trace identity stable even if an unused third library also
    # contains a private function with the same spelling.
    source = """llo 1
define llo @run() system %size {
  %x = call i64 @left(i64 1)
  %y = call i64 @right(i64 %x)
  ret i64 %y
}
"""
    for name, path, amount in [("left", a, 4), ("right", b, 6), ("unused", bad, 99)]:
        path.write_text(f"""define private i64 @local(i64 %x) {{
  %v = add i64 %x, {amount}
  ret i64 %v
}}
define i64 @{name}(i64 %x) {{
  %r = call i64 @local(i64 %x)
  ret i64 %r
}}
""")
    invoke(t.llvm / "llvm-as", b, "-o", blob)
    expected = t.compile(source, "left-first", links(a, blob)).read_bytes()
    local_trace = t.work / "locals.json"
    assert launch(LOCAL, t.file, *links(a, b), f"--trace={local_trace}") == "11"
    for i, pair in enumerate([(blob, a), (bad, b, a), (b, a, bad)]):
        assert t.compile(source, f"locals{i}", links(*pair)).read_bytes() == expected
    assert launch(BROADCAST, t.file, *links(b, a), f"--replay={local_trace}") == "11"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        test(Runner(sys.argv, directory))
    print("Direct LLO 1 source and LLVM library tests passed")
