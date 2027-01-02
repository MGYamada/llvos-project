"""LLO 1 source, LLVM verification, linear tickets and CPU execution."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def invoke(*cmd, error=None, placement=None, stdin=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    if placement is not None:
        env["LLVOS_PLACEMENT"] = placement
    r = subprocess.run(list(map(str, cmd)), input=stdin, capture_output=True, text=True, timeout=30, env=env)
    if error is None:
        if r.returncode:
            raise AssertionError((cmd, r.returncode, r.stdout, r.stderr))
    elif r.returncode == 0 or error not in r.stdout + r.stderr:
        raise AssertionError((cmd, r.returncode, r.stdout, r.stderr, error))
    return r.stdout.strip()


def test(tools, llvm, work, mpi=None):
    cli = tools / "llvos"
    source = ROOT / "examples/llo1-step.llo"
    sample = source.read_text()
    image = work / "step.image"
    invoke(cli, "--check", source)
    assert invoke(cli, "--run-ref", source, 3) == "4"
    entry = json.loads(invoke(cli, "--inspect", source, 3, 0, "--json"))["symbol"]
    for rank in (0, 1, 2):
        rank_ir = invoke(cli, "--emit-llvm", source, 3, rank)
        assert f"call ptr %alloc(i64 2, i64 {rank}, i64 3, i64 4" in rank_ir
        assert "@" + entry in rank_ir and "@llvos.launch" not in rank_ir
        invoke(llvm / "opt", "-passes=verify", "-disable-output", "-", stdin=rank_ir)
    invoke(cli, "--emit-llvm", source, 3, 3, error="rank outside MPI world")
    ir = invoke(cli, "--emit-llo-ir", source)
    module = work / "generated.ll"
    module.write_text(ir)
    bitcode = work / "generated.bc"
    invoke(llvm / "llvm-as", module, "-o", bitcode)
    invoke(llvm / "opt", "-passes=verify", "-disable-output", bitcode)
    assert '"llvos.borrow"="mut"' in invoke(llvm / "llvm-dis", bitcode, "-o", "-")
    for path in (module, bitcode):
        invoke(cli, "--emit-image", path, "-o", image, error="must be a .llo file")
        invoke(cli, "--check", source, f"--link-llvm={path}", error="expected")
    module.write_text(sample)
    invoke(cli, "--check", module, error="must be a .llo file")
    bad = work / "bad.llo"
    bad.write_text(ir)
    invoke(cli, "--emit-image", bad, "-o", image, error="expected 'llo 1'")
    for old, new, reason in [
        ("wait %t", "wait %t\n  wait %t", "already waited"),
        ("wait %t", "wait %x", "unknown ticket"),
        ("wait %t", "release %x", "outstanding mutable borrow"),
        ("wait %t", "%b = launch @step(%x)", "outstanding mutable borrow"),
        ("wait %t", "", "outstanding mutable borrow"),
        ("release %x", "", "allocation not released"),
        ("release %x", "release %x\n  release %x", "not a live allocation"),
        ("ret i64 %v", "ret void", "expected ret i64"),
        ("alloc i64 4", "alloc i64 0", "invalid allocation length"),
        ("alloc i64 4", "alloc i64 %nodes", "undefined value"),
        ("system 2", "system 0", "logical process count"),
        ("system 2", "system %other", "undefined value"),
        ("@step(%x)", "@other(%x)", "unknown kernel"),
    ]:
        bad.write_text(sample.replace(old, new))
        invoke(cli, "--check", bad, error=reason)
    dup = sample.replace("wait %t", "wait %t\n  wait %t")
    report = json.loads(invoke(cli, "--check", "-", "--json", stdin=dup, error="already-waited"))
    assert report["diagnostics"][0]["line"] == 12

    multi = work / "multi.llo"
    multi.write_text(sample + "\ndefine llo @size() system %size {\n  ret i64 %size\n}\n")
    invoke(cli, "--check", multi, error="select one entry")
    assert invoke(cli, "--run-ref", multi, 3, "--entry=size") == "3"

    invoke(cli, "--emit-image", source, "-o", image)
    invoke(cli, "--check-image", image)
    broken_utf8 = work / "malformed.image"
    broken_utf8.write_bytes(image.read_bytes().replace(b"@step", b"@st\xffp"))
    invoke(cli, "--check-image", broken_utf8, error="invalid UTF-8 in Image")
    damaged = work / "bad.image"
    for field in ("generation", "image"):
        damaged.write_text(image.read_text().replace(f'"{field}":1', f'"{field}":2'))
        invoke(cli, "--check-image", damaged, error="unsupported LLO generation or Image version")
    damaged.write_text(image.read_text().replace('["wait","%t"]', '["wait","%t"],["wait","%t"]'))
    invoke(cli, "--check-image", damaged, error="already waited")
    twice = work / "twice.ll"
    twice.write_text("define i64 @twice(i64 %n) { %v = mul i64 %n, 2\n ret i64 %v }\n")
    bc = work / "twice.bc"
    invoke(llvm / "llvm-as", twice, "-o", bc)
    fn = work / "linked.llo"
    fn.write_text(sample.replace("add i64 %index, 1", "call i64 @twice(i64 %index)")
                  .replace("@run() system 2", "@run(i64 %P) system %P")
                  .replace("alloc i64 4", "alloc i64 %P"))
    invoke(cli, "--check", fn, error="unresolved i64 function")
    linked = work / "linked.image"
    for path in (twice, bc):
        opt = f"--link-llvm={path}"
        assert invoke(cli, "--run-ref", fn, 3, opt, "--llvos-arg=P=8") == "6"
        invoke(cli, "--emit-image", fn, opt, "-o", linked)
    invoke(cli, "--check-image", linked, "--llvos-arg=P=0", error="logical process count")
    twice.unlink()
    bc.unlink()

    # Overlapping launches on distinct allocations and old-value reads.
    two = work / "two.llo"
    two.write_text(sample.replace("%v = add i64 %index, 1",
        "%old = load i64 %dst, %index\n  %v = add i64 %old, %dst.len")
        .replace("alloc i64 4", "alloc i64 4 init 9\n  %y = alloc i64 1 init 5")
        .replace("wait %t", "%u = launch @step(%y)\n  wait %u\n  release %y\n  wait %t"))
    assert invoke(cli, "--run-ref", two, 3) == "13"
    extra = work / "two.image"
    invoke(cli, "--emit-image", two, "-o", extra)
    if mpi is None:
        return

    def run(n, file, *options, **kwargs):
        return invoke(mpi, "-n", n, tools / "llvos-image", file, *options, **kwargs)

    assert run(1, image, "-O0") == "4"
    for policy, layout in [("-O0", "0,2"), ("-O2", "2,0")]:
        assert run(3, image, policy, placement=layout) == "4"
    assert run(3, linked, "--llvos-arg=P=8") == "6"
    assert run(3, extra, placement="2,0") == "13"
    for rank in ["2", "-1", "x", "", "2147483648"]:
        run(2, image, placement="0," + rank, error=f"PID 1: rank '{rank}' outside MPI world of size 2")
    run(2, damaged, error="already waited")
    run(2, broken_utf8, error="invalid UTF-8 in Image")
    run(2, linked, "--llvos-arg=P=2", error="entry load out of bounds")
    for layout, count in [("", 0), ("0", 1), ("0,1,0", 3)]:
        unit = "entry" if count == 1 else "entries"
        run(2, image, placement=layout, error=f"each of 2 logical PIDs, got {count} {unit}")
    run(4, linked, "--llvos-arg=P=5", placement="0,1,2,3", error="each of 5 logical PIDs, got 4 entries")
    run(4, linked, "--llvos-arg=P=5", placement="0,1,2,4,0", error="PID 3: rank '4' outside MPI world of size 4")
    runner = tools / "llvos-image"
    # A rank with no work still votes on the input and on JIT readiness.
    invoke(mpi, "-n", 1, runner, image, ":", "-n", 2, runner, extra,
           error="inconsistent inputs across ranks")
    invoke(mpi, "-n", 1, runner, damaged, ":", "-n", 2, runner, image,
           error="already waited")
    invoke(mpi, "-n", 1, runner, linked, "--llvos-arg=P=4", ":",
           "-n", 2, runner, linked, "--llvos-arg=P=8", error="inconsistent inputs across ranks")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(sys.argv[1]), Path(sys.argv[2]), Path(tmp),
             Path(sys.argv[3]) if len(sys.argv) > 3 else None)
    print("LLO 1 checks passed")
