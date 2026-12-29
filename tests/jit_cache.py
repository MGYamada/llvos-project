"""ORC object reuse never bypasses admission, placement or trace checks."""

import os
from pathlib import Path
import re
import stat
import sys
import tempfile

from native import ROOT, check, rows, run


def main(tools, llvm, mpi):
    cli, opt, lli = (tools / name for name in ("llvos", "llvos-opt", "llvos-lli"))
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        cache = root / "private cache"
        env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
        local = dict(env, LLVOS_TIMING="1", LLVOS_JIT_CACHE=str(cache))
        job, fast, app = root / "job.bc", root / "fast.bc", root / "app"
        source = ROOT / "examples/llvm-worker.llo"
        run([tools / "llvos-as", source, "-o", job], env=env)
        run([opt, "-O2", job, "-o", fast], env=env)
        run([cli, fast, "-o", app], env=env, limit=90)

        def launch(status, path=job, flags=(), ranks=2, settings=local):
            ref, _ = run([cli, "--run-ref", fast if path == app else path, ranks, *flags], env=settings)
            command = [app] if path == app else [lli, "--llvos-broadcast", *flags, path]
            data, log = run([mpi, "-n", ranks, *command], env=settings)
            check(rows(ref) == rows(data), (data, ref))
            states = re.findall(r"LLVOS cache rank=(\d+) status=(\w+) lookup_ms=", log)
            check({int(rank) for rank, _ in states} == set(range(ranks)), log)
            expect = [status] * ranks if isinstance(status, str) else status
            check(sorted(s for _, s in states) == sorted(expect), log)
            check(log.count(" compile_ms=") == ranks - expect.count("hit"), log)
            check(log.count(" load_ms=") == expect.count("hit") and log.count("bind_ms=") == ranks, log)

        launch("off", settings=dict(env, LLVOS_TIMING="1"))
        check(not cache.exists(), cache)
        launch("miss")
        entries = sorted(cache.glob("*.llvos-obj"))
        check(len(entries) == 2 and stat.S_IMODE(cache.stat().st_mode) == 0o700, entries)
        for path in entries:
            check(stat.S_IMODE(path.stat().st_mode) == 0o600, path)
        launch("hit", source)
        launch("hit")
        launch("miss", fast)
        launch("hit", app)
        launch("miss", ranks=3)
        launch("miss", settings=dict(local, LLVOS_PLACEMENT="1,0"))
        launch("hit", settings=dict(local, LLVOS_PLACEMENT="1,0"))
        capture = root / "dump"
        capture.mkdir()
        log = dict(local, LLVOS_JIT_DUMP=str(capture))
        for trace in ("WINDOW", "PROTOCOL", "LIFETIME"):
            log[f"LLVOS_{trace}_TRACE"] = str(capture)
        launch("hit", fast, settings=log)
        run([cli, "--check-traces", fast, 2, capture, "--lifetime"], env=env)
        run([cli, "--inspect", fast, 2, 1, "--jit-dump", capture], env=env)
        run([llvm / "opt", "-passes=verify", "-disable-output", capture / "rank-1.after.ll"], env=env)

        a, b = entries
        a.write_bytes(b.read_bytes())
        launch(["invalid", "hit"])
        a.write_bytes(b"truncated")
        buf = bytearray(b.read_bytes())
        buf[-1] ^= 1
        b.write_bytes(buf)
        launch("invalid")
        launch("hit")
        protected = root / "untouched"
        protected.write_bytes(b"untouched")
        a.unlink()
        a.symlink_to(protected)
        b.chmod(0o644)
        launch("invalid")
        check(protected.read_bytes() == b"untouched" and not a.is_symlink(), a)
        launch("hit")
        unsafe = root / "unsafe"
        unsafe.mkdir()
        unsafe.chmod(0o755)
        data, err = run([mpi, "-n", 1, lli, job, ":", "-n", 1, "env", f"LLVOS_JIT_CACHE={unsafe}", lli, job],
                        env=local, success=False, expected_exit=2)
        check(not data and "private directory" in err and not list(unsafe.iterdir()), err)

        template = ROOT / "examples/profile.llo"
        param = "--llvos-arg=N="
        for status, n in [("miss", 256), ("hit", 256), ("miss", 512), ("hit", 256)]:
            launch(status, template, [param + str(n)])
        for value, expected in [("512", "inconsistent"), ("invalid", "input")]:
            data, err = run([mpi, "-n", 1, lli, param + "256", template, ":",
                             "-n", 1, lli, param + value, template], env=local, success=False, expected_exit=2)
            check(not data and expected in err and "LLVOS cache rank=" not in err, err)


if __name__ == "__main__":
    main(*(Path(x).absolute() for x in sys.argv[1:]))
