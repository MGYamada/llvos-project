"""Record CLI and MPI wall times. Only correctness, never speed, affects exit status."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests"))
from native import check, rows


def measure(args):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    tools, stock = args.tools.resolve(), args.llvm.resolve()
    source = ROOT / "examples/llvm-worker.llo"
    ranks = args.ranks

    def call(argv, expected=0, timing=False):
        start = time.perf_counter_ns()
        p = subprocess.run(list(map(str, argv)), capture_output=True, timeout=90,
                           env=dict(env, LLVOS_TIMING="1") if timing else env)
        elapsed = (time.perf_counter_ns() - start) / 1e6
        check(p.returncode == expected, (argv, p.returncode, p.stderr[:2048]))
        return elapsed, p.stdout.decode(), p.stderr.decode()

    meta = dict(revision=args.revision, machine=platform.machine(), os=platform.platform(),
                cpu=platform.processor() or platform.machine(),
                cpu_count=os.cpu_count(), linking=args.linking, ranks=ranks, samples=args.samples,
                input=str(source.relative_to(ROOT)), sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                llvm=call([stock / "llvm-config", "--version"])[1].strip(),
                lean=call(["lean", "--version"])[1].strip(),
                mpi=call([args.mpiexec, "--version"])[1].splitlines()[:3],
                provider=env.get("FI_PROVIDER"), placement="one host, default",
                baseline="supplied executable" if args.baseline else "current source-linked executable")
    record = dict(environment=meta, series={})

    def sample(label, operation):
        readings = [operation() for _ in range(args.samples + 1)]
        wall = [r["wall_ms"] for r in readings[1:]]
        record["series"][label] = dict(first=readings[0], repetitions=readings[1:],
                                      median_ms=statistics.median(wall), min_ms=min(wall), max_ms=max(wall))

    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        host = root / "host.ll"
        host.write_text(source.read_text().split("define llo ")[0])
        bc, optimized = root / "host.bc", root / "host-o2.bc"

        def pipeline(assembler, optimizer, interpreter):
            start = time.perf_counter_ns()
            assemble = call([assembler, host, "-o", bc])[0]
            optimize = call([optimizer, "-O2", bc, "-o", optimized])[0]
            execute = call([interpreter, optimized], expected=10)[0]
            return dict(wall_ms=(time.perf_counter_ns() - start) / 1e6,
                        assemble_ms=assemble, optimize_ms=optimize, execute_ms=execute)

        optimizer, interpreter = tools / "llvos-opt", tools / "llvos-lli"
        sample("llvm", lambda: pipeline(stock / "llvm-as", stock / "opt", stock / "lli"))
        sample("llvos_cli", lambda: pipeline(tools / "llvos-as", optimizer, interpreter))
        module, binary = root / "program.bc", root / "program"
        baseline = args.baseline or root / "default"
        if not args.baseline:
            call([tools / "llvos", source, "-o", baseline])
        meta["baseline_sha256"] = hashlib.sha256(baseline.read_bytes()).hexdigest()
        call([optimizer, "-O2", source, "-o", module])
        call([tools / "llvos", module, "-o", binary])
        reference = rows(call([tools / "llvos", "--run-ref", source, ranks])[1])

        def launch(command, timed=True):
            elapsed, out, err = call([args.mpiexec, "-n", ranks, *command], timing=timed)
            check(rows(out) == reference, out)
            phases = {}
            if timed:
                for line in err.splitlines():
                    if line.startswith("LLVOS timing rank="):
                        fields = dict(re.findall(r"(\w+)=([\d.]+)", line))
                        rank = int(fields.pop("rank"))
                        phases[rank] = {k: float(v) for k, v in fields.items()}
                check(set(phases) == set(range(ranks)) and all(len(v) == 5 for v in phases.values()), err)
            return dict(wall_ms=elapsed, ranks=phases)

        sample("embedded_default", lambda: launch([baseline], not args.baseline))
        sample("source", lambda: launch([interpreter, source]))
        sample("source_broadcast", lambda: launch([interpreter, "--llvos-broadcast", source]))
        sample("bc_o2", lambda: launch([interpreter, module]))
        sample("bc_o2_broadcast", lambda: launch([interpreter, "--llvos-broadcast", module]))
        sample("embedded_o2", lambda: launch([binary]))
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tools", type=Path, default=ROOT / "build/native/bin")
    parser.add_argument("--llvm", type=Path, required=True)
    parser.add_argument("--mpiexec", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--linking", choices=["shared", "static"], required=True)
    parser.add_argument("--ranks", type=int, default=3)
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--baseline", type=Path, help="pre-change executable built from examples/llvm-worker.llo")
    args = parser.parse_args()
    if min(args.samples, args.ranks) < 1:
        parser.error("samples and ranks must be positive")
    print(json.dumps(measure(args), indent=2))
