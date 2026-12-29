"""ABI 11 preserves typed, ordered bindings and independent dynamic extents."""

import json
import os
from pathlib import Path
import sys
import tempfile

from native import ROOT, check, rows, run


def arguments(n=5, m=3, seed=7, enabled="true"):
    return [f"--llvos-arg={k}={v}" for k, v in zip(("N", "M", "seed", "enabled"), (n, m, seed, enabled))]


def main(tools, llvm, mpi):
    cli, opt, lli = (tools / name for name in ("llvos", "llvos-opt", "llvos-lli"))
    source = ROOT / "examples/parameters.llo"
    env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)

        def invoke(*args, **kwargs):
            return run(args, env=kwargs.pop("env", env), cwd=d, **kwargs)

        def reject(path, reason, *args):
            data, _ = invoke(cli, "--check", path, "--json", *args, success=False, expected_exit=1)
            diags = json.loads(data)["diagnostics"]
            check(reason in diags[0]["message"], diags)
            return diags[0]

        job, plain, app, original = (d / name for name in ("job.bc", "job.ll", "app", "original.bc"))
        invoke(opt, "-O3", source, "-o", original)
        invoke(llvm / "opt", "-O2", original, "-S", "-o", plain)
        invoke(llvm / "llvm-as", plain, "-o", job)
        invoke(cli, job, "-o", app, limit=90)
        for path in (source, job, plain):
            report = json.loads(invoke(cli, "--check", path, "--json")[0])
            signature = [(p["type"], p["name"]) for p in report["unbound"]]
            check(signature == [("i64", "N"), ("i64", "M"), ("i32", "seed"), ("i1", "enabled")], report)
            inspect = json.loads(invoke(cli, "--inspect", path, "--json")[0])
            check(inspect["abi"] == 11 and inspect["parameter"] is None and
                  inspect["extents"] == [[0, "N"], [1, "M"]], inspect)
            check([p["minimum"] for p in inspect["parameters"]] == [1, 1, 0, 0], inspect)
            check([v["count"] for v in inspect["regions"]] == [None, None], inspect)
            for flags, why in [(arguments()[:-1], "missing"), (arguments() + arguments(), "duplicate"),
                               ([*arguments(), "--llvos-arg=other=1"], "unknown"),
                               (arguments(n=0), "out of range"), (arguments(m=2**60), "out of range"),
                               (arguments(seed=2**32), "out of range"), (arguments(enabled=2), "out of range"),
                               (arguments(seed="true"), "invalid value"), (arguments(enabled="x"), "invalid value")]:
                reject(path, why, *flags)

        for n, m, seed, enabled in [(5, 3, 7, 1), (1, 9, 2**32 - 1, 0), (8, 1, 2**32 - 1, 1)]:
            flags = arguments(n, m, seed, enabled)
            ref = rows(invoke(cli, "--run-ref", job, 3, *flags)[0])
            check([r for _, r in ref[0, 0]] == [n * seed * enabled, m*(m-1)//2], ref)
            report = json.loads(invoke(cli, "--inspect", job, 3, 0, *flags, "--json")[0])
            check([v["count"] for v in report["regions"]] == [n, m], report)
            for k, cmd in enumerate([[lli, source], [lli, "--llvos-broadcast", job], [app]]):
                capture = d / f"traces-{n}-{k}"
                capture.mkdir()
                local = dict(env, **{f"LLVOS_{t}_TRACE": str(capture) for t in ("PROTOCOL", "WINDOW", "LIFETIME")})
                out, _ = invoke(mpi, "-n", 3, *cmd, *reversed(flags), env=local)
                check(rows(out) == ref, out)
                canonical = json.loads((capture / "rank-0.llvproto").read_text().splitlines()[2])
                check(canonical["version"] == 11 and canonical["binding"]["values"] == [n, m, seed, enabled],
                      canonical)
                replay = [cli, "--check-traces", source, 3, capture, "--lifetime"]
                invoke(*replay, *arguments(f"00{n}", m, seed, "true" if enabled else "false"))
                _, err = invoke(*replay, *arguments(n, m, 0, enabled), success=False)
                check("different program image" in err, err)

        # The whole vector is agreed after parsing. Spelling and order can
        # differ, even when only rank 0 has the input.
        first = [mpi, "-n", 1, lli, "--llvos-broadcast", job, *arguments(), ":",
                 "-n", 1, lli, "--llvos-broadcast", "missing"]
        out, _ = invoke(*first, *reversed(arguments("05", "003", 7, 1)))
        check([v for _, v in rows(out)[0, 0]] == [35, 3], out)
        for flags in [arguments(seed=6), arguments(m=2), arguments(enabled="false"), arguments()[:-1]]:
            out, err = invoke(*first, *flags, success=False, expected_exit=2)
            check(not out and "inconsistent global program" in err, err)

        shape = d / "shape.llo"
        shape.write_text("""define llo @boot(i64 %n, i64 %m, i64 %v) {
  %a = alloc i64 %n across all
  %l, %r = split %a at 4
  %joined = merge %l, %r
  %b = alloc i64 %m across all
  %t = launch @fill(i64 %v) write %b
  wait %t
  %w = borrow.window read %b from 1 count 2 on 0
  %s = window.sum i64 %w
  close %w
  print i64 %s
  release %joined
  release %b
  ret void
}
""")
        shape_bc = d / "shape.bc"
        invoke(tools / "llvos-as", shape, "-o", shape_bc)
        vals = ["--llvos-arg=n=5", "--llvos-arg=m=3", f"--llvos-arg=v={2**64 - 1}"]
        reject(shape_bc, "expected at least 5", "--llvos-arg=n=4", *vals[1:])
        reject(shape_bc, "expected at least 3", vals[0], "--llvos-arg=m=2", vals[2])
        for i, (name, low, high) in enumerate([("n", 5, 2**60-1), ("m", 3, 2**60-1), ("v", 0, 2**64-1)]):
            flags = vals.copy()
            flags[i] = f"--llvos-arg={name}=invalid"
            dgn = reject(shape_bc, "invalid value", *flags)
            check(f"{low}..{high}" in dgn["suggestion"], dgn)
        boolean = reject(source, "invalid value", *arguments(enabled="yes"))
        check("true/false" in boolean["suggestion"], boolean)
        out, _ = invoke(mpi, "-n", 3, lli, *vals, shape_bc)
        check(rows(out)[0, 0][0][1] == 2**64 - 2, out)

        invalid = d / "invalid.llo"
        for old, new, why in [("i64 %N,", "i32 %N,", "allocation length"),
                              ("i32 %seed", "i65 %seed", "must be i1..i64"),
                              ("i1 %enabled)", "i1 %seed)", "duplicate @boot"),
                              ("i32 %seed", "i01 %seed", "must be i1..i64"),
                              ("%wide =", "%seed =", "read-only")]:
            invalid.write_text(source.read_text().replace(old, new))
            reject(invalid, why)
        decision = (ROOT / "examples/decision.llo").read_text().replace(
            "@boot()", "@boot(i1 %debug, i64 %sender)").replace("icmp eq i64 %rank, 3", "icmp eq i64 %rank, %sender")
        invalid.write_text(decision)
        invoke(cli, "--check", invalid, "--llvos-arg=debug=false", "--llvos-arg=sender=3")
        reject(invalid, "rank 3 has no path", "--llvos-arg=debug=1", "--llvos-arg=sender=0")

        for old, new in [('"version":11', '"version":10'), ('"extents":[[0,0]', '"extents":[[0,2]'),
                         ('"extents":[[0,0]', '"extents":[[1,0]'), ('"type":"i32"', '"type":"i65"')]:
            damaged = plain.read_text().replace(old.replace('"', r'\22'), new.replace('"', r'\22'), 1)
            check(damaged != plain.read_text(), old)
            invalid.write_text(damaged)
            reject(invalid, "invalid LLVOS image")


if __name__ == "__main__":
    main(*(Path(x).absolute() for x in sys.argv[1:]))
