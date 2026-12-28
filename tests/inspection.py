"""Connect distributed source sites with checked plans and observed ORC kernels."""

import json
import os
from pathlib import Path
import re
import sys
import tempfile

from native import ROOT, check, rows, run


def main(tools, stock, mpi):
    cli, assembler, opt, lli = (tools / t for t in ("llvos", "llvos-as", "llvos-opt", "llvos-lli"))
    env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    examples = ROOT / "examples"

    def inspect(path, *args, local=env):
        text, _ = run([cli, "--inspect", path, *args, "--json"], env=local)
        doc = json.loads(text)
        check(doc["version"] == 1, doc)
        return doc

    def refuse(path, why, *args, local=env):
        out, err = run([cli, "--inspect", path, *args], env=local, success=False, expected_exit=1)
        check(not out and why in err, (path, why, out, err))

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        src = examples / "llvm-worker.llo"
        plain, fast, ir, rebuilt = (root / x for x in ("job.bc", "O2.bc", "job.ll", "round.bc"))
        run([assembler, src, "-o", plain], env=env)
        run([opt, "-O2", plain, "-o", fast], env=env)
        run([tools / "llvos-dis", fast, "-o", ir], env=env)
        run([stock / "llvm-as", ir, "-o", rebuilt], env=env)
        run([stock / "opt", "-O2", rebuilt, "-o", fast], env=env)
        original = ir.read_text()
        check("!llvos.calls.v1" in original, original[-250:])
        lines = [i for i, s in enumerate(src.read_text().splitlines(), 1)
                 if " = launch @" in s or " = spawn @" in s]
        for path, kind in [(src, "source"), (plain, "bitcode"), (fast, "bitcode"),
                           (ir, "ir"), (rebuilt, "bitcode")]:
            d = inspect(path)
            check(d["kind"] == "straight-line" and d["abi"] == 9 and d["format"] == kind, d)
            check(d["containerVersion"] == (None if path == src else 1), d)
            check(d["locations"] == ("source" if path == src else "metadata"), d)
            check(d["policy"] == ("default" if path in (src, plain) else "O2"), d)
            check(d["prediction"] is None and d["observation"] is None, d)
            check(d["workers"] == [dict(id=3, inputs=["i64"], output="i64", name="@triangular")], d)
            check([c["line"] for c in d["calls"]] == lines, d)
            check([(c["operation"], c["site"], c["functions"]) for c in d["calls"]] ==
                  [("spawn", 0, ["@worker3"]), ("launch", 2, ["@worker3", "@range3"])], d)
            check(d["regions"] == [dict(block=0, id=1, element="i64", count=5, shared=False)], d)
            check([(l["site"], l["access"], l["count"]) for l in d["loans"]] ==
                  [(2, "write", 5), (3, "read", 5)], d)
        text, _ = run([cli, "--inspect", fast], env=env)
        check("@triangular(i64) -> i64" in text and "JIT O2" in text and "@range3" in text, text)

        # Optional labels can disappear or become unreadable. No admission,
        # placement, output or replay check may depend on them.
        stripped = original.partition("!llvos.calls.v1")[0]
        unknown = root / "old.ll"
        damaged = [stripped, stripped.replace(r"version\22:9", r"version\22:8"),
                   original.replace("@triangular", "@bad name"),
                   original.replace("@triangular", "@other", 1)]
        for value in ["i32 4", "null", '!"bad"', r'!"bad\0Aline"', '!"' + "[" * 90 + '"']:
            damaged.append(re.sub(r"^!0 = .*", lambda _: "!0 = !{" + value + "}", original, flags=re.M))
        for i, contents in enumerate(damaged):
            check(original != contents, i)
            unknown.write_text(contents)
            d = inspect(unknown, 3, 1)
            check(d["abi"] == (8 if i == 1 else 9) and d["workers"][0]["name"] is None, d)
            check(d["locations"] == "unknown", d)
            check(all(c["line"] is None for c in d["calls"]), d)
            check(d["prediction"]["pids"] == [1], d)
        unknown.write_text(stripped)
        text, _ = run([cli, "--inspect", unknown], env=env)
        check("line unknown" in text and "worker 3  unknown" in text, text)
        refuse(src, "outside MPI world", 3, 3)
        refuse(src, "no @boot parameters", "--llvos-arg=N=8")
        host = root / "ordinary.ll"
        host.write_text("define i32 @main() { ret i32 0 }\n")
        refuse(host, "distributed program")

        def observe(path, label, *flags, local=env):
            directory = root / label
            directory.mkdir()
            opts = dict(local, LLVOS_JIT_DUMP=str(directory))
            for key in ("PROTOCOL", "WINDOW", "LIFETIME"):
                opts[f"LLVOS_{key}_TRACE"] = str(directory)
            out, _ = run([mpi, "-n", 3, lli, "--llvos-broadcast", *flags, path], env=opts)
            ref, _ = run([cli, "--run-ref", path, 3, *flags], env=local)
            check(rows(out) == rows(ref), (out, ref))
            run([cli, "--check-traces", path, 3, directory, "--lifetime", *flags], env=local)
            reports = []
            for rank in range(3):
                r = inspect(path, 3, rank, "--jit-dump", directory, *flags, local=local)
                log = r["observation"]
                check(log["size"] == 3 and log["rank"] == rank and log["policy"] == r["policy"], r)
                before, after = [(directory / f"rank-{rank}.{phase}.ll").read_text()
                                 for phase in ("before", "after")]
                functions = {f["name"]: f for f in log["functions"]}
                check(set(functions) == {name for c in r["calls"] for name in c["functions"]}, r)
                for name, f in functions.items():
                    check(f["before"] > 0 and name + "(" in before, f)
                    check((name + "(" in after) == (f["after"] is not None), f)
                    for caller in f["inlinedInto"]:
                        check("call i64 " + name + "(" in before and "call i64 " + name + "(" not in after, f)
                        check(caller in functions, caller)
                reports.append((r, functions))
            return directory, reports

        dump, reports = observe(fast, "triangular")
        for r, funcs in reports:
            w = funcs["@worker3"]
            check(w["after"] and w["pipelineApplied"] and w["inlinedInto"] == ["@range3"], r)
        # Stripping the table preserves the optimized image and trace identity.
        run([cli, "--check-traces", unknown, 3, dump, "--lifetime"], env=env)
        check(inspect(unknown, 3, 0, "--jit-dump", dump)["observation"] ==
              reports[0][0]["observation"], unknown)
        refuse(plain, "different JIT policy", 3, 0, "--jit-dump", dump)
        refuse(fast, "world size or rank", 4, 0, "--jit-dump", dump)
        refuse(fast, "different program image", 3, 0, "--jit-dump", dump,
               local=dict(env, LLVOS_PLACEMENT="2,1,0"))
        log_path = dump / "rank-0.jit.json"
        actual = json.loads(log_path.read_text())
        for key, value, why in [("rank", 1, "world size or rank"), ("functions", [], "missing JIT"),
                                ("functions", actual["functions"] * 2, "inconsistent JIT")]:
            log_path.write_text(json.dumps({**actual, key: value}))
            refuse(fast, why, 3, 0, "--jit-dump", dump)

        profile = root / "profile.bc"
        run([assembler, examples / "profile.llo", "-o", profile], env=env)
        d = inspect(profile)
        check(d["kind"] == "template" and d["abi"] == 10, d)
        check(d["parameter"] == dict(name="N", type="i64", minimum=256, value=None), d)
        check(d["regions"][0]["count"] is None and str(2**60-1) not in json.dumps(d), d)
        check([b["successors"] for b in d["blocks"]] == [[1], [1, 2], []], d)
        read = d["loans"][-1]
        check(read["offsetRegister"] == 4 and read["windowCount"] == 256, d)
        refuse(profile, "missing @boot", 3, 0)
        flag = "--llvos-arg=N=512"
        dump, reports = observe(profile, "sqrt", flag)
        for r, funcs in reports:
            w = funcs["@worker3"]
            check(w["after"] is None and w["inlinedInto"] == ["@range3"], r)
            check(r["parameter"]["value"] == r["regions"][0]["count"] == 512, r)
        text, _ = run([cli, "--inspect", profile, 3, 0, "--jit-dump", dump, flag], env=env)
        check("observed JIT rank 0" in text and "removed  always-inline into @range3" in text, text)
        refuse(profile, "different program image", 3, 0, "--jit-dump", dump, "--llvos-arg=N=256")

        _, reports = observe(examples / "leapfrog.llo", "stencils")
        r, funcs = reports[1]
        check(r["kind"] == "control" and r["prediction"]["pids"] == [1, 4], r)
        check(r["calls"][1]["functions"] == ["@worker4", "@stencil0", "@edge0"], r)
        check(funcs["@worker4"]["inlinedInto"] == ["@edge0", "@stencil0"], funcs)
        shared = examples / "shared.llo"
        dump, reports = observe(shared, "shared")
        for r, _ in reports:
            check(r["regions"][0]["shared"] and r["observation"]["domains"] == [0, 0, 0], r)
        log_path = dump / "rank-1.jit.json"
        actual = json.loads(log_path.read_text())
        log_path.write_text(json.dumps({**actual, "domains": [1, 0, 0]}))
        refuse(shared, "invalid domain leader", 3, 1, "--jit-dump", dump)

        _, reports = observe(src, "placed", local=dict(env, LLVOS_PLACEMENT="2,2,0"))
        r, funcs = reports[1]
        check(r["prediction"]["pids"] == [] and all(c["pids"] == [] for c in r["calls"]), r)
        check(r["calls"][0]["functions"] == [] and funcs["@worker3"]["after"] is None, r)
        print("Verified source sites, stripped bitcode, rank projections and actual JIT inlining", flush=True)


if __name__ == "__main__":
    main(*(Path(path).absolute() for path in sys.argv[1:]))
