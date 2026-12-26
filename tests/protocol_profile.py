#!/usr/bin/env python3
"""Compare adapter observations with independent PMPI calls on real ranks."""

import os
from pathlib import Path
import sys
import tempfile

from native import ROOT, check, rows, run


def expected_calls(events):
    # This fixture has no pending workers while MPI requests are active.
    # Completion therefore occurs at consumption, in reverse ticket order.
    posted = {}
    calls = []
    for line in events:
        kind, step, ticket, *args = line.split()
        if kind == "irecv":
            key = (step, ticket, *args[2:4])
            check(key not in posted, f"duplicate request {key}")
            posted[key] = str(len(posted))
            args = args[4:]
        elif kind == "isend":
            args = args[4:]
        elif kind == "received":
            key = (args[-1], ticket, *args[2:4])
            args = [posted[key]] + args[4:-1]
        elif kind == "join":
            args = args[2:]
        elif kind in ("completed", "reduce", "root"):
            args = args[1:]
        else:
            continue
        calls.append(" ".join([kind] + args))
    return calls


def main(launcher, config, probe):
    compiler = ROOT / ".lake/build/bin/llvos"
    with tempfile.TemporaryDirectory(prefix="llvos protocol ") as tmp:
        directory = Path(tmp)
        # Only the first sum is observable in the program output.
        source = directory / "profile.llo"
        text = (ROOT / "examples/protocol.llo").read_text()
        source.write_text("\n".join(line for line in text.splitlines()
                                    if "print" not in line or "%sum1" in line) + "\n")
        flags = config.read_text().splitlines()
        flags.insert(1, str(probe))
        link = directory / "test.link"
        link.write_text("\n".join(flags) + "\n")
        env = dict(os.environ, LLVOS_LINK_CONFIG=str(link))
        env.pop("LLVOS_WINDOW_TRACE", None)
        env.pop("LLVOS_LIFETIME_TRACE", None)
        env.pop("LLVOS_HOST_TRACE", None)
        env.pop("LLVOS_ARENA_LIMIT_BYTES", None)
        exe = directory / "profile"
        run([compiler, source, "-o", exe], env=env)
        normal = {}
        for n, mode in [(1, "ok"), (2, "ok"), (3, "ok"), (8, "ok"), (2, "swap"), (2, "sum")]:
            capture = directory / f"{mode}-{n}"
            capture.mkdir()
            job = dict(env, LLVOS_PROTOCOL_TRACE=str(capture), LLVOS_TEST_PROTOCOL=mode)
            reference, _ = run([compiler, "--run-ref", source, n])
            check(rows(reference) == ["rank=0 pid=0 site=4 result=21"], reference)
            out, _ = run([launcher, "-np", n, exe], cwd=directory, env=job)
            check(rows(out) == rows(reference), f"output changed\n{out}\n{reference}")
            report, error = run([compiler, "--check-protocol-trace", source, n, capture],
                                success=mode == "ok")
            differences = []
            for rank in range(n):
                trace = (capture / f"rank-{rank}.llvproto").read_text().splitlines()
                predicted = expected_calls(trace[3:-1])
                observed = (capture / f"rank-{rank}.pmpi").read_text().splitlines()
                check(len(predicted) == len(observed), (predicted, observed))
                differences.extend((rank, a, b) for a, b in zip(predicted, observed) if a != b)
                if n == 2:
                    if mode == "ok":
                        normal[rank] = observed
                    else:
                        wanted = []
                        for call in normal[rank]:
                            op, *args = call.split()
                            if mode == "swap" and (rank, op) in ((0, "isend"), (1, "received")):
                                args[-1] = {"0": "2", "2": "0"}.get(args[-1], args[-1])
                            if mode == "sum" and (rank, call) in (
                                    (1, "reduce 0 1 306"), (0, "root 721")):
                                args[-1] = str(int(args[-1]) + 1)
                            wanted.append(" ".join([op] + args))
                        check(observed == wanted, (rank, observed, wanted))
            if mode == "ok":
                check(not differences, differences)
                print(f"PMPI matched at N={n}. {report.strip()}", flush=True)
            elif mode == "swap":
                check(differences == [(0, "isend 1 0 1 0", "isend 1 0 1 2"),
                                      (0, "isend 1 0 1 2", "isend 1 0 1 0")], differences)
                check("rank 1 event" in error and "received step=7 ticket=2" in error and
                      "value expected 0, got 2" in error, error)
                print(f"Same sums and output, swapped words detected. {error.strip()}", flush=True)
            else:
                check(differences == [(1, "reduce 0 1 306", "reduce 0 1 307")], differences)
                check("rank 0 event" in error and "root step=11 site=5" in error and
                      "value expected 721, got 722" in error, error)
                print(f"Unprinted sum mismatch detected. {error.strip()}", flush=True)


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
