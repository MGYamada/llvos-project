"""Keep distributed JIT policy distinct from stock LLVM container verification."""

import json
import os
from pathlib import Path
import sys
import tempfile

from native import ROOT, check, rows, run


def main(tools, llvm, mpi):
    opt, cli, lli = (tools / name for name in ("llvos-opt", "llvos", "llvos-lli"))
    env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    source = ROOT / "examples/llvm-worker.llo"
    policies = {"O0": ["-O0"], "O1": ["--passes", "default<O1>"], "O2": ["-O2"],
                "O3": ["-O3"], "Os": ["-Os"], "Oz": ["-p=default<Oz>"],
                "instcombine": ["-passes=instcombine"], "simplifycfg": ["-p", "simplifycfg"],
                "instcombine,simplifycfg": ["-passes", "instcombine,simplifycfg"]}
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)

        def execute(*args, **kwargs):
            return run(args, env=kwargs.pop("env", env), cwd=root, **kwargs)

        expected = rows(execute(cli, "--run-ref", source, 3)[0])
        base = root / "existing.bc"
        execute(opt, "-O2", source, "-o", base)
        for policy, flags in policies.items():
            tmp_ir, job, path = root / "job.ll", root / "job.bc", root / f"{policy}.bc"
            execute(opt, *flags, "-S", base, "-o", tmp_ir)
            execute(llvm / "llvm-as", tmp_ir, "-o", job)
            execute(llvm / "opt", "-O2", job, "-o", job.with_suffix(".stock"))
            execute(opt, "-passes=verify", job.with_suffix(".stock"), "-o", path)
            capture = root / policy
            capture.mkdir()
            config = dict(env, LLVOS_TRACE="1", LLVOS_JIT_DUMP=str(capture))
            for key in ("PROTOCOL", "WINDOW", "LIFETIME"):
                config[f"LLVOS_{key}_TRACE"] = str(capture)
            result, log = execute(mpi, "-n", 3, lli, "--llvos-broadcast", path, env=config)
            check(rows(result) == expected and log.count(f"policy={policy}\n") == 3, (policy, result, log))
            execute(cli, "--check-traces", source, 3, capture, "--lifetime")
            view = json.loads(execute(cli, "--inspect", path, 3, 0, "--jit-dump", capture, "--json")[0])
            observation = view["observation"]
            check(view["policy"] == observation["policy"] == policy, view)
            check(any(f["pipelineApplied"] for f in observation["functions"]) == (policy != "O0"), view)
            for rank in range(3):
                after = capture / f"rank-{rank}.after.ll"
                execute(llvm / "opt", "-passes=verify", "-disable-output", after)
                text = after.read_text()
                if policy == "O0":
                    check(text == (capture / f"rank-{rank}.before.ll").read_text(), text)
                if policy in ("Os", "Oz"):
                    check("optsize" in text and ("minsize" in text) == (policy == "Oz"), text)
            if policy in ("O0", "O3", "Oz", "instcombine,simplifycfg"):
                app = root / "linked"
                execute(cli, path, "-o", app, limit=90)
                result, log = execute(mpi, "-n", 3, app, env=dict(env, LLVOS_TRACE="1"))
                check(rows(result) == expected and f"policy={policy}\n" in log, (result, log))

        for flags in (["-O0", "-O3"], ["-passes=simplifycfg,instcombine"], ["-O2", "-p", "instcombine"]):
            output = root / "existing"
            output.write_bytes(b"unchanged")
            _, error = execute(opt, *flags, source, "-o", output, success=False)
            check("unsupported option" in error and output.read_bytes() == b"unchanged", error)
        out, err = execute(mpi, "-n", 1, lli, root / "O1.bc", ":", "-n", 1, lli, root / "O3.bc",
                           success=False, expected_exit=2, limit=20)
        check(not out and "inconsistent global program" in err, (out, err))


if __name__ == "__main__":
    main(*(Path(x).absolute() for x in sys.argv[1:]))
