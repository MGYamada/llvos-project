#!/usr/bin/env python3
"""Compare lifetime replay with independently observed PMPI calls."""

from collections import Counter
import json
import os
from pathlib import Path
import sys
import tempfile

from native import ROOT, check, rows, run


def expected_calls(rank, domains, events, totals, protocol):
    """Project the lifetime stream onto the calls intercepted by the C probe."""
    calls = []
    windows, slots = {}, {}
    waiting = None
    spawns = set()
    for index, (kind, step, handle, *args) in enumerate(events):
        if kind == "init":
            check(args[-2:] == ["1", "1"], args)
            calls += ["init " + " ".join(args[:3]), "vote 1 1", "vote 1 1"]
        elif kind == "comm-open":
            leader, size = map(int, args)
            check(leader == domains[rank], domains)
            calls.append(f"comm-open {domains[:rank].count(leader)} {size}")
        elif kind == "ready":
            calls.append("vote " + " ".join(args))
        elif kind in ("map-open", "rma-open"):
            windows[handle] = len(windows)
            calls.append(f"{kind} {windows[handle]} " + " ".join(args))
        elif kind in ("lock", "unlock", "epoch-start", "epoch-end", "map-free", "rma-free"):
            calls.append(f"{kind} {windows[handle]}")
        elif kind == "domain-sync":
            sync = f"sync {windows[args[0]]}"
            calls.extend([sync, "barrier", sync])
        elif kind == "host-release":
            calls.append("barrier")
        elif kind == "request":
            slot, direction, peer = args
            check((handle, slot) not in slots, (handle, slot))
            slots[handle, slot] = len(slots)
            calls.append(f"request {slots[handle, slot]} {direction} {peer}")
        elif kind == "retired":
            count, blocking, cleared = args
            check(count == cleared, args)
            ordinals = [str(slots[handle, str(i)]) for i in range(int(count))]
            calls.append(f"retired {blocking} " + " ".join(ordinals))
        elif kind == "group":
            spawns.add(handle)
        elif kind == "waiting":
            waiting = handle
        elif kind == "field" and handle == waiting:
            if protocol or handle not in spawns:
                calls.append(f"sum {args[0]} {totals[step, handle]}")
            waiting = None
        elif kind == "task-done":
            # Coverage precedes the two syncs and the domain barrier.
            offset = 3 if events[index - 1][:2] == ["domain-sync", step] else 0
            calls.insert(len(calls) - offset, "sum " + " ".join(args))
        elif kind == "committed" and args[0] == "1":
            calls.append("sum " + " ".join(args[1:]))
        elif kind in ("comm-free", "finalize", "finalized"):
            calls.append(kind)
    return calls


def profile(directory, rank):
    return (directory / f"rank-{rank}.pmpi").read_text().splitlines()


def compare(directory, n):
    traces, totals = [], Counter()
    for rank in range(n):
        lines = (directory / f"rank-{rank}.llvlife").read_text().splitlines()
        domains = json.loads(lines[1])
        events = [line.split() for line in lines[3:-1]]
        traces.append((domains, events))
        for kind, step, handle, *args in events:
            if kind == "field":
                totals[step, handle] += int(args[0])
    for rank, (domains, events) in enumerate(traces):
        protocol = (directory / f"rank-{rank}.llvproto").exists()
        predicted = expected_calls(rank, domains, events, totals, protocol)
        observed = profile(directory, rank)
        check(predicted == observed, f"rank {rank}\nexpected {predicted}\nobserved {observed}")


def main(launcher, config, probe):
    compiler = ROOT / ".lake/build/bin/llvos_model_tests"
    with tempfile.TemporaryDirectory(prefix="llvos lifetime ") as tmp:
        directory = Path(tmp)
        flags = config.read_text().splitlines()
        flags.insert(1, str(probe))
        link = directory / "profile.link"
        link.write_text("\n".join(flags) + "\n")
        env = dict(os.environ, LLVOS_LINK_CONFIG=str(link))
        for key in ("LLVOS_WINDOW_TRACE", "LLVOS_PROTOCOL_TRACE", "LLVOS_LIFETIME_TRACE", "LLVOS_HOST_TRACE",
                    "LLVOS_ARENA_LIMIT_BYTES", "LLVOS_TRACE", "LLVOS_PLACEMENT",
                    "LLVOS_HOST_LIMIT_BYTES", "LLVOS_WINDOW_DISABLE"):
            env.pop(key, None)

        sources = {name: ROOT / f"examples/{name}.llo"
                   for name in ("lifetime", "protocol", "shared", "epochs")}
        # Idle ranks must neither read a missing PID nor enter a membership
        # collective. The second job owns its snapshot after source release.
        sources["single"] = directory / "single.llo"
        sources["single"].write_text("""system @s = ring 2
define llo @boot() {
  %g = spawn @identity(i64 %pid) on 1
  %v = wait %g
  %h = spawn @square(i64 %v) on 1
  release %v
  wait %h
  ret void
}
""")
        # A longer task gives Testall an opportunity to retire both batches.
        # Scheduling may still leave some requests for a blocking wait.
        sources["progress"] = directory / "progress.llo"
        long_worker = "define i64 @long(i64 %x0) {\n" + "".join(
            f"  %x{i+1} = add i64 %x{i}, 1\n" for i in range(128)) + "  ret i64 %x128\n}\n"
        sources["progress"].write_text(sources["lifetime"].read_text().replace(
            "define llo @boot", long_worker + "define llo @boot").replace(
            "  %shared =", "  %slow = spawn @long(i64 %pid) on all\n  wait %slow\n  %shared =").replace(
            "alloc.shared i64 10", "alloc.shared i64 1048576"))
        for name, src in sources.items():
            run([compiler, src, "-o", directory / name], env=env)

        def job(label, mode="ok"):
            capture = directory / label
            capture.mkdir()
            return capture, dict(env, LLVOS_LIFETIME_TRACE=str(capture),
                                 LLVOS_TEST_PROFILE=str(capture), LLVOS_TEST_LIFETIME=mode)

        for name, n, cap in [("lifetime", n, None) for n in (1, 2, 3, 7)] + [
                ("single", 3, None), ("progress", 2, None), ("protocol", 2, None), ("epochs", 3, None),
                ("shared", 3, None), ("shared", 2, 64), ("shared", 1, 32)]:
            capture, settings = job(f"{name}-{n}")
            if name == "progress":
                settings.update(LLVOS_PROTOCOL_TRACE=str(capture), LLVOS_WINDOW_TRACE=str(capture))
            if cap:
                settings["LLVOS_ARENA_LIMIT_BYTES"] = str(cap)
            elif name in ("epochs", "shared"):
                settings["LLVOS_HOST_LIMIT_BYTES"] = "1024"
            out, err = run([launcher, "-np", n, directory / name],
                           cwd=directory, env=settings, success=not cap)
            if cap:
                check(not out and "arena bytes" in err, err)
            else:
                expected, _ = run([compiler, "--run-ref", sources[name], n], env=settings)
                check(rows(out) == rows(expected), (out, expected))
            report, _ = run([compiler, "--check-lifetime-trace", sources[name], n, capture] +
                            (["--rejected"] if cap else []), env=settings)
            compare(capture, n)
            print(f"PMPI matched {name}. {report.strip()}", flush=True)
            if name == "progress":
                run([compiler, "--check-traces", sources[name], n, capture, "--lifetime"])
                early = sum(line.startswith("retired 0 ") for r in range(n)
                            for line in profile(capture, r))
                print(f"PMPI saw {early} of 4 batches retire during CPU progress", flush=True)
            if name in ("single", "protocol", "epochs", "shared"):
                # These fixtures have no CPU wait racing MPI completions.
                # Compare the entire intercepted sequence with recording off.
                plain = directory / f"plain-{name}-{n}"
                plain.mkdir()
                control = dict(settings, LLVOS_TEST_PROFILE=str(plain))
                control.pop("LLVOS_LIFETIME_TRACE")
                untraced, _ = run([launcher, "-np", n, directory / name], cwd=directory,
                                  env=control, success=not cap)
                check(rows(untraced) == rows(out) and not list(plain.glob("*.llvlife")), untraced)
                for rank in range(n):
                    a, b = profile(capture, rank), profile(plain, rank)
                    check(a == b, f"recording changed rank {rank} resource calls\n{a}\n{b}")
                    if name == "single":
                        # After the three startup votes there is no MPI work before teardown.
                        check(b[1:] == ["vote 1 1"] * 3 + ["finalize", "finalized"], b)
        print("Matched PMPI resource calls with the LLVOS recorder disabled", flush=True)

        # Incompatible images cannot share a replay header. They must still
        # finalize once, before the conditional communicator split.
        capture, settings = job("different-images")
        out, err = run([launcher, "-n", 1, directory / "shared", ":",
                        "-n", 1, directory / "protocol"], cwd=directory, env=settings, success=False)
        check(not out and "inconsistent global program" in err, err)
        check(not list(capture.glob("*.llvlife")), "unexpected capture before image agreement")
        for rank in range(2):
            calls = profile(capture, rank)
            check(calls[0].startswith("init 5 0 ") and calls[1:] == [
                "vote 1 1", f"vote {1-rank} 0", "finalize", "finalized"], calls)

        # A remote veto must reach rank zero even though its own check passes.
        capture, settings = job("peer-version", "peer-version")
        out, err = run([launcher, "-np", 2, directory / "shared"], cwd=directory,
                       env=settings, success=False, expected_exit=2)
        check(not out and "requires MPI standard 5.0" in err, (out, err))
        check(not list(capture.glob("*.llvlife")), "capture before version agreement")
        for rank in range(2):
            check((capture / f"rank-{rank}.pmpi").stat().st_mode & 0o077 == 0,
                  "non-private PMPI capture")
            calls = profile(capture, rank)
            check(calls[0].startswith("init 5 0 ") and calls[1:] == [
                f"version 5 {rank}", f"vote {1-rank} 0", "finalize", "finalized"], calls)
        print("MPI 5.0/5.1 disagreement rejected before execution, both ranks finalized once",
              flush=True)

        # The remaining injected errors use a one-process test executable.
        for mode in ("init-error", "insufficient-thread-level", "lock-error",
                     "finalize-error", "thread"):
            capture, settings = job(mode, mode)
            out, err = run([launcher, "-np", 1, directory / "shared"], cwd=directory,
                           env=settings, success=mode == "thread")
            calls = profile(capture, 0)
            path = capture / "rank-0.llvlife"
            if mode == "init-error":
                check(calls == ["init-error"] and not path.exists(), calls)
                continue
            if mode == "insufficient-thread-level":
                check("MPI_THREAD_FUNNELED" in err and not out and not path.exists(), err)
                check(calls[0].startswith("init 5 0 ") and
                      calls[1:] == ["vote 0 0", "finalize", "finalized"], calls)
                continue
            _, error = run([compiler, "--check-lifetime-trace", sources["shared"], 1, capture],
                           success=False)
            if mode == "thread":
                check("result=154" in out and "MPI main thread" in error, (out, error))
                check(calls[-2:] == ["finalize", "finalized"], calls)
            else:
                check("missing finalization marker" in error, error)
                if mode == "lock-error":
                    check("LLVOS fatal" in err and calls[-1] == "abort 1" and
                          "finalize" not in calls, (err, calls))
                else:
                    # Simulate an error return after real PMPI shutdown.
                    check(calls[-2:] == ["finalize", "finalized"], calls)
                    check("finalized " not in path.read_text(), "false completion")
        print("Pre-agreement shutdown, failed init, abort, failed finalize and thread checks passed",
              flush=True)


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
