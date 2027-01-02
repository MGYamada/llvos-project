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
from support import check


def measure(args):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    tools, stock = args.tools.resolve(), args.llvm.resolve()
    source = ROOT / "examples/llo1-step.llo"
    ranks = args.ranks

    def call(argv, expected=0, timing=False, cache=None):
        settings = dict(env, LLVOS_TIMING="1") if timing else env
        if cache is not None:
            settings = dict(settings, LLVOS_JIT_CACHE=str(cache))
        start = time.perf_counter_ns()
        p = subprocess.run(list(map(str, argv)), capture_output=True, timeout=90,
                           env=settings)
        elapsed = (time.perf_counter_ns() - start) / 1e6
        check(p.returncode == expected, (argv, p.returncode, p.stderr[:2048]))
        return elapsed, p.stdout.decode(), p.stderr.decode()

    meta = dict(revision=args.revision, machine=platform.machine(), os=platform.platform(),
                cpu=platform.processor() or platform.machine(),
                cpu_count=os.cpu_count(), linking=args.linking, ranks=ranks, samples=args.samples,
                input=str(source.relative_to(ROOT)), input_bytes=source.stat().st_size,
                sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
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
        host.write_text("define i32 @main() { ret i32 10 }\n")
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
        module, binary = root / "program.image", root / "program"
        baseline = args.baseline or root / "default"
        if not args.baseline:
            call([tools / "llvos", source, "-o", baseline])
        meta["baseline_sha256"] = hashlib.sha256(baseline.read_bytes()).hexdigest()
        call([tools / "llvos", "--emit-image", source, "-o", module])
        call([tools / "llvos", "--embed-image", module, "-o", binary])
        reference = call([tools / "llvos", "--run-ref", source, ranks])[1]
        check(reference == "4\n", reference)
        meta["image_bytes"] = module.stat().st_size

        def launch(command, timed=True, cache=None):
            elapsed, out, err = call([args.mpiexec, "-n", ranks, *command], timing=timed, cache=cache)
            check(out == reference, out)
            phases, states = {}, {}
            if timed:
                for line in err.splitlines():
                    if line.startswith(("LLVOS timing rank=", "LLVOS phases rank=", "LLVOS cache rank=")):
                        fields = dict(re.findall(r"(\w+)=([\d.]+)", line))
                        rank = int(fields.pop("rank"))
                        phases.setdefault(rank, {}).update({k: float(v) for k, v in fields.items()})
                        if line.startswith("LLVOS cache "):
                            states[rank] = re.search(r"status=(\w+)", line)[1]
                required = {"read_ms", "broadcast_ms", "admission_ms", "jit_ms", "execute_ms",
                            "mpi_init_ms", "bind_ms", "specialize_ms", "lookup_ms", "store_ms"}
                check(set(states) == set(phases) == set(range(ranks)), err)
                for rank, values in phases.items():
                    operation = "load_ms" if states[rank] == "hit" else "compile_ms"
                    check(set(values) == required | {operation}, err)
            return dict(wall_ms=elapsed, ranks=phases, cache=states)

        sample("embedded_default", lambda: launch([baseline], not args.baseline))
        sample("source", lambda: launch([interpreter, source]))
        sample("source_broadcast", lambda: launch([interpreter, "--llvos-broadcast", source]))
        runner = tools / "llvos-image"
        sample("image_o0", lambda: launch([runner, module, "-O0"]))
        sample("image_o2", lambda: launch([runner, module, "-O2"]))
        sample("embedded_o2", lambda: launch([binary, "-O2"]))
        sample("image_o2_cached", lambda: launch([runner, module, "-O2"], cache=root / "objects"))
        cached = record["series"]["image_o2_cached"]
        check(set(cached["first"]["cache"].values()) == {"miss"}, cached)
        check(all(set(r["cache"].values()) == {"hit"} for r in cached["repetitions"]), cached)
        for series in record["series"].values():
            runs = series["repetitions"]
            if runs[0].get("ranks"):
                series["median_rank_ms"] = {
                    key: statistics.median(max(r[key] for r in run["ranks"].values()) for run in runs)
                    for key in runs[0]["ranks"][0]
                }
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
    parser.add_argument("--baseline", type=Path, help="pre-change executable built from examples/llo1-step.llo")
    args = parser.parse_args()
    if min(args.samples, args.ranks) < 1:
        parser.error("samples and ranks must be positive")
    print(json.dumps(measure(args), indent=2))
