#!/usr/bin/env python3
"""Check trace hooks against PMPI and test sum-preserving perturbations."""

import json
import os
from pathlib import Path
import sys
import tempfile

from native import ROOT, check, rows, run


# This fixture has exactly one shared allocation, no tasks or spawn/wait,
# and a single reduction for the additive epoch. Only the first and last
# shared allocation operations fall outside the Window protocol.
SOURCE = """system @cells = ring 3
define llo @boot() {
  %mapped = alloc.shared i64 10 across all
  %data = alloc i64 10 across all
  %dst = borrow.window write %data from 1 count 9 on 1 via rma
  window.put i64 5 to %dst
  close %dst
  %changes = borrow.window add %data on all
  window.add i64 %pid to %changes
  close %changes
  %src = borrow.window read %data on 0 via messages
  %x = window.sum i64 %src
  close %src
  print i64 %x
  %rma = borrow.window read %data on 2 via rma
  %y = window.sum i64 %rma
  close %rma
  print i64 %y
  %put = borrow.window write %mapped on 0
  window.put i64 11 to %put
  close %put
  %view = borrow.window read %mapped on 1
  %z = window.sum i64 %view
  close %view
  print i64 %z
  release %data
  release %mapped
  ret void
}
"""


def expected_calls(events):
    # Initialization publishes the zero-filled shared allocation.
    calls = ["sync", "barrier", "sync"]
    payload = False
    for line in events:
        kind, _, _, *args = line.split()
        if kind in ("get", "put", "query", "ack") or (kind == "data" and payload):
            calls.append(" ".join([kind] + args))
        elif kind in ("send", "recv"):
            calls.append(" ".join([kind] + args[:3]))
        elif kind == "create":
            calls.append(" ".join([kind] + args[1:]))
        elif kind in ("fence-open", "fence-close", "free", "barrier", "sync"):
            calls.append(kind)
        payload = kind in ("send", "recv")
    return calls + ["free"]  # Release of the shared allocation.


def main(launcher, config, probe):
    compiler = ROOT / ".lake/build/bin/llvos_model_tests"
    with tempfile.TemporaryDirectory(prefix="llvos profile ") as tmp:
        directory = Path(tmp)
        source = directory / "profile.llo"
        source.write_text(SOURCE)
        flags = config.read_text().splitlines()
        flags.insert(1, str(probe))
        link = directory / "test.link"
        link.write_text("\n".join(flags) + "\n")
        env = dict(os.environ, LLVOS_LINK_CONFIG=str(link))
        env.pop("LLVOS_ARENA_LIMIT_BYTES", None)
        env.pop("LLVOS_PROTOCOL_TRACE", None)
        env.pop("LLVOS_LIFETIME_TRACE", None)
        env.pop("LLVOS_HOST_TRACE", None)
        env.pop("LLVOS_TEST_SWAP", None)
        env.pop("LLVOS_TEST_SPLIT", None)
        env.pop("LLVOS_TEST_PUT", None)
        exe = directory / "profile"
        run([compiler, source, "-o", exe], env=env)
        reference, _ = run([compiler, "--run-ref", source, 3])
        check(reference.count("result=75") == 2 and "result=110" in reference, reference)
        original = []
        for mode in ("normal", "swapped", "split", "changed-put"):
            swapped = mode == "swapped"
            capture = directory / mode
            capture.mkdir()
            job = dict(env, LLVOS_WINDOW_TRACE=str(capture))
            if swapped:
                job["LLVOS_TEST_SWAP"] = "1"
            if mode == "split":
                job["LLVOS_TEST_SPLIT"] = "1"
            if mode == "changed-put":
                job["LLVOS_TEST_PUT"] = "1"
            out, _ = run([launcher, "-np", 3, exe], cwd=directory, env=job)
            check(rows(out) == rows(reference), f"output changed\n{out}\n{reference}")
            report, error = run([compiler, "--check-window-trace", source, 3, capture],
                                success=mode in ("normal", "split"))
            if mode == "changed-put":
                check("rank 0 event" in error and "data step=4 handle=2" in error and
                      "expected 5, got 4" in error and "after stored" in error, error)
                print(f"Detected changed Put on the owner before readback: {error.strip()}")
                continue
            if not swapped:
                print(report.strip(), flush=True)
            else:
                check("rank 0 event" in error and "data step=" in error and
                      "expected 1, got 2" in error and "after recv" in error, error)
                print(f"Detected exchanged partials despite identical output: {error.strip()}")
            total = 0
            for rank in range(3):
                log = (capture / f"rank-{rank}.llvtrace").read_text().splitlines()
                events = log[3:-1]
                if mode == "split":
                    check(json.loads(log[1]) == [0, 1, 0], log[1])
                    if rank == 0:
                        step = next(line.split()[1] for line in events if line.startswith("query "))
                        check(any(line.startswith(f"send {step} ") for line in events),
                              "the same put must use shared mapping and a remote message")
                applied = [line for line in events if line.startswith("apply ")]
                check(applied, f"missing owner updates at rank {rank}")
                if mode != "normal":
                    check(applied == original[rank], f"owner updates changed at rank {rank}")
                else:
                    original.append(applied)
                actual = (capture / f"rank-{rank}.pmpi").read_text().splitlines()
                expected = expected_calls(events)
                if not swapped or rank == 0:
                    check(actual == expected, f"rank {rank} probe disagrees\n{actual}\n{expected}")
                else:
                    differences = [(a, e) for a, e in zip(actual, expected) if a != e]
                    check(len(actual) == len(expected) and
                          differences == [(f"data {3-rank}", f"data {rank}")], differences)
                total += sum(not line.startswith("data ") for line in actual)
            if not swapped:
                print(f"Matched {total} PMPI calls across three ranks ({mode}), including setup and free")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
