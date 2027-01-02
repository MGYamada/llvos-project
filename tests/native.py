#!/usr/bin/env python3
"""Compare native MPI/ORC execution with the sequential Lean interpreter."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def run(args, *, cwd=ROOT, env=None, success=True, limit=45, expected_exit=None):
    proc = subprocess.Popen(
        list(map(str, args)), cwd=cwd, env=env, start_new_session=True,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    try:
        out, err = proc.communicate(timeout=limit)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        raise RuntimeError(f"timeout in {args}\n{out}\n{err}") from None
    if (proc.returncode == 0) != success or (
            expected_exit is not None and proc.returncode != expected_exit):
        raise RuntimeError(f"exit {proc.returncode} in {args}\n{out}\n{err}")
    return out, err


def check(condition, why):
    if not condition:
        raise AssertionError(why)


RECORD = re.compile(r"rank=(0|[1-9][0-9]*) pid=(0|[1-9][0-9]*) "
                    r"site=(0|[1-9][0-9]*) result=(0|[1-9][0-9]*|f0x[0-9a-f]{8}(?:[0-9a-f]{8})?)")


def rows(text):
    """Each logical process has an ordered stream. Launcher interleaving is free."""
    streams = {}
    for line in text.splitlines():
        match = RECORD.fullmatch(line)
        check(match, f"malformed LLVOS output: {line!r}")
        rank, pid, site = map(int, match.group(1, 2, 3))
        value = match.group(4)
        if not value.startswith("f0x"):
            value = int(value)
            check(value < 2**64, f"result outside unsigned i64: {line}")
        streams.setdefault((rank, pid), []).append((site, value))
    return streams


def check_streams():
    a = "rank=1 pid=1 site=4 result=8\n"
    b = "rank=1 pid=1 site=6 result=14\n"
    c = "rank=0 pid=0 site=11 result=94\n"
    d = "rank=1 pid=3 site=0 result=2\n"
    expected = rows(a + b + c + d)
    check(rows(c + a + d + b) == expected, "interleaved streams")
    check(rows(a + a)[1, 1] == [(4, 8), (4, 8)], "repeated prints")
    for changed in (b + a + c + d, a + b + b + c + d, a + c + d):
        check(rows(changed) != expected, "damaged PID stream was accepted")
    for bad in (a + "\n", a + "trailing text", a.replace("1 ", "01 "),
                b.replace("14", "18446744073709551616")):
        try:
            rows(bad)
        except AssertionError:
            continue
        raise AssertionError(f"malformed output was accepted: {bad!r}")


def check_protocol(compiler, src, n, env):
    """Independent oracle for every projection of examples/protocol.llo."""
    for rank in range(n):
        text, _ = run([compiler, "--emit-protocol", src, n, rank], env=env)
        plan = json.loads(text)
        check((plan["rank"], plan["size"], plan["nodes"]) == (rank, n, 7), text)
        local = plan["projection"]
        pids = list(range(rank, 7, n))
        check(local["pids"] == pids, text)
        calls = [op["world"]["call"] for op in local["steps"] if "world" in op]
        expected = [{"join": {"ticket": i, "members": "all", "dest": i}} for i in (0, 1, 3, 2)]
        expected += [{"sum": {"site": i + 2, "input": i, "root": 0}} for i in (2, 3)]
        check(calls == expected, text)
        links, words = [], []
        for pid in pids:
            prev, nxt = (pid - 1) % 7, (pid + 1) % 7
            recv = None if prev % n == rank else prev % n
            send = None if nxt % n == rank else nxt % n
            links.append(dict(pid=pid, source=prev, destination=nxt, recvRank=recv, sendRank=send))
            words.extend([pid, prev, nxt, -1 if recv is None else recv, -1 if send is None else send])
        exchanges = [op["exchange"] for op in local["steps"] if "exchange" in op]
        check(exchanges == [dict(ticket=i+2, input=i, dir="next", links=links) for i in (0, 1)], text)
        ir, _ = run([compiler, "--emit-llvm", src, n, rank], env=env)
        tables = re.findall(r"^@routes(\d+) = .*?\] \[(.*)\]$", ir, re.MULTILINE)
        actual = [(int(ticket), list(map(int, re.findall(r"i64 (-?\d+)", data))))
                  for ticket, data in tables]
        check(actual == ([(2, words), (3, words)] if pids else []), f"route table mismatch\n{ir}")


def check_windows(compiler, src, n, env):
    """Reconstruct epochs.llo from logical intervals, then check JSON and LLVM."""
    # handle, region, first, length, users, group, open, accesses, close, commit
    windows = [
        (2, 0, 1, 5, range(5), 2, 2, [6, 7], 13, 13),
        (3, 0, 3, 4, [4], 2, 3, [8], 9, 13),
        (4, 1, 0, 2, [1], 4, 4, [10], 11, 11),
        (5, 0, 0, 7, range(5), 2, 5, [], 12, 13),
        (6, 0, 2, 3, [0], 6, 14, [15], 16, 16),
        (7, 0, 0, 7, [0], None, 17, [18], 19, 19),
        (9, 1, 0, 2, [0], None, 21, [22], 23, 23),
    ]
    values = {6: 7, 7: 7, 8: 11, 10: 97, 15: 2**64 - 1}
    # Construct an independent owner map one word at a time.
    arenas = []
    for size in (7, 2):
        arena, cursor = [], [0] * n
        for pid in range(5):
            owner = pid % n
            for _ in range(size // 5 + int(pid < size % 5)):
                arena.append((pid, owner, cursor[owner]))
                cursor[owner] += 1
        arenas.append(arena)

    for rank in range(n):
        text, _ = run([compiler, "--emit-windows", src, n, rank], env=env)
        view = json.loads(text)
        expected, moves, commands = [], [], {}
        controls, reductions, distributed = [], {}, set()

        def control(step, resource, phase, amount=0):
            controls.append(dict(call=dict(step=step, resource=resource, phase=phase), amount=amount))

        for wid, region, first, count, users, group, opened, sites, closed, commit in windows:
            active = sorted({pid % n for pid in users})
            local = [pid for pid in users if pid % n == rank]
            adding = group is not None
            expected.append(dict(handle=wid, region=region, first=first, count=count, group=group,
                                 mode="add" if adding else "read", participants=active,
                                 localPids=local, opened=opened, sites=sites, closed=closed, commit=commit))
            fragments = []
            for pid, owner, offset in arenas[region][first:first+count]:
                if fragments and fragments[-1][0] == pid:
                    fragments[-1][3] += 1
                else:
                    fragments.append([pid, owner, offset, 1])
            descriptor = [3, wid, region, users[0], 2 if adding else 0, group or 0,
                          len(active), len(fragments), *active]
            remote = [f for f in fragments if active != [f[1]]]
            if adding:
                reductions.setdefault((commit, group), []).extend(f[1] for f in fragments)
                if remote:
                    distributed.add((commit, group))
            elif remote:
                control(opened, wid, "expose", sum(f[3] for f in remote if f[1] == rank))
                for _, owner, offset, length in remote:
                    control(sites[0], wid, dict(fenced=dict(owner=owner, offset=offset, words=length)))
                control(closed, wid, "release")
            for pid, owner, offset, length in fragments:
                descriptor.extend([owner, offset, length, 0 if active == [owner] else 3 if adding else 2])
                for participant in active:
                    src_rank, dst_rank = (participant, owner) if adding else (owner, participant)
                    if rank in (src_rank, dst_rank):
                        moves.append(dict(step=commit if adding else sites[0], handle=wid,
                                          source=src_rank, target=dst_rank, owner=owner, ownerPid=pid,
                                          offset=offset, count=length,
                                          route="local" if owner == participant else
                                          "messages" if adding else "rma"))
            commands[opened] = descriptor
            commands[closed] = [7, wid, int(closed == commit)]
            for site in sites:
                if adding:
                    data = [item for pid in local for item in (pid, values[site])]
                    commands[site] = [6, wid, 0, len(local), *data]
                else:
                    commands[site] = [4, wid, wid + 1]
        for commit, group in distributed:
            owners = reductions[commit, group]
            control(commit, group, dict(acknowledge=dict(fragments=len(owners))), owners.count(rank))
        controls.sort(key=lambda x: x["call"]["step"])
        moves.sort(key=lambda x: (x["step"], x["handle"]))
        check(view == dict(size=n, rank=rank, nodes=5, windows=expected, transfers=moves, controls=controls),
              f"window projection mismatch at {n}/{rank}\n{text}")
        ir, _ = run([compiler, "--emit-llvm", src, n, rank], env=env)
        tables = re.findall(r"^@mem\d+ = .*?\] \[(.*)\]$", ir, re.MULTILINE)
        args = [list(map(int, re.findall(r"i64 (\d+)", data))) for data in tables]
        actual = [row for row in args if 3 <= row[0] <= 7]
        check(actual == [commands[pos] for pos in sorted(commands)],
              f"window ABI mismatch at {n}/{rank}\n{ir}")


def check_trace_rejection(compiler, directory, traces):
    """Corrupt copies of successful runs. Check diagnostic location and fail closed."""
    rejected = 0

    def trial(label, rank, transform, diagnostic="event", n=3, protocol=False, lifetime=False):
        nonlocal rejected
        base = traces / f"{label}-{n}"
        src = directory / f"{label}.llo"
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            target = Path(tmp) / "damaged"
            shutil.copytree(base, target)
            suffix = "llvlife" if lifetime else "llvproto" if protocol else "llvtrace"
            family = "lifetime" if lifetime else "protocol" if protocol else "window"
            option = f"--check-{family}-trace"
            path = target / f"rank-{rank}.{suffix}"
            original = path.read_text().splitlines()
            damaged = transform(original.copy())
            check(damaged != original, "trace mutation did not change anything")
            path.write_text("\n".join(damaged) + "\n")
            out, error = run([compiler, option, src, n, target], success=False)
            check(not out and f"rank {rank}" in error and diagnostic in error,
                  f"expected rank {rank} and {diagnostic}, got {out}\n{error}")
            rejected += 1

    def event(prefix, change):
        def edit(lines):
            i = next(i for i, line in enumerate(lines) if line.startswith(prefix))
            args = lines[i].split()
            if change == "drop":
                del lines[i]
            elif change == "duplicate":
                lines.insert(i, lines[i])
            elif change == "swap":
                lines[i], lines[i+1] = lines[i+1], lines[i]
            else:
                index, new = change
                args[index] = str(new)
                lines[i] = " ".join(args)
            return lines
        return edit

    # Duplicate an equal-valued PID or a physical word without changing
    # the number of records, their totals, or the final printed result.
    for prefix, change in [
            ("snapshot 6 2 4 ", (3, 1)), ("snapshot 7 2 ", (1, 6)),
            ("snapshot 7 2 ", (-1, 42)), ("snapshot 8 ", "drop"),
            ("close 9 ", (-1, 1)), ("close 13 ", "swap"), ("add 8 ", (2, 2)),
            ("send 13 ", (4, 1)), ("recv 13 ", (3, 2)), ("recv 13 ", (5, 2)),
            ("data 13 ", (3, 0)), ("local-add 13 ", "drop"),
            ("apply 13 2 0 1 ", (4, 0)), ("apply 13 2 ", "duplicate"),
            ("apply 13 3 ", (5, 0)), ("apply 13 5 ", "drop"),
            ("apply 16 ", (-1, 70)), ("ack 13 ", (4, 12)),
            ("create 17 ", (4, 8)), ("free 19 ", "drop")]:
        trial("epochs", 1, event(prefix, change))
    trial("epochs", 0, event("get 18 ", (4, 3)))
    trial("epochs", 0, event("result 18 ", (-1, 390)))
    trial("epochs", 6, event("fence-close ", "drop"), n=7)
    trial("shared", 1, event("query ", (3, 1)))
    trial("shared", 1, event("store ", (4, 1)))
    trial("shared", 2, event("barrier ", "swap"))
    trial("shared", 2, event("sync ", "drop"))
    trial("put-rma", 1, event("put ", (4, 42)))
    trial("put-rma", 0, event("stored ", "drop"))
    trial("shared", 0, event("stored ", (4, 17)))
    trial("put-messages", 1, event("send ", (5, 31)))
    trial("cotangent", 1, event("snapshot ", (4, 100)))
    trial("epochs", 1, event("data ", (3, 2**64)), "exceeds 64 bits")
    trial("epochs", 1, event("data ", (3, "-1")), "invalid event word")
    trial("epochs", 1, lambda lines: lines[:-1], "finalization")
    trial("epochs", 1, lambda lines: lines + ["incomplete"], "finalization")
    trial("epochs", 1, event("LLVOS_WINDOW_TRACE ", (1, 2)), "version")
    trial("epochs", 1, event("LLVOS_WINDOW_TRACE ", (3, 0)), "rank or world size")
    trial("epochs", 1, event("LLVOS_WINDOW_TRACE ", (4, 1)), "different run")
    trial("epochs", 1, lambda lines: lines[:2] + ["{}"] + lines[3:], "program image")
    trial("shared", 1, lambda lines: lines[:1] + ["[0,1,2]"] + lines[2:], "domain map")
    for files in (2, 4):
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            for rank in range(files):
                shutil.copyfile(traces / "epochs-3" / f"rank-{rank % 3}.llvtrace",
                                Path(tmp) / f"rank-{rank}.llvtrace")
            _, error = run([compiler, "--check-window-trace", directory / "epochs.llo", 3, tmp],
                           success=False)
            check("expected 3 rank traces" in error, error)
            rejected += 1
    print(f"Rejected {rejected} damaged Window traces", flush=True)
    rejected = 0
    for prefix, edit in [
            ("exchange 4 ", (4, 1)), ("exchange 5 ", (3, 0)),
            ("copy 4 ", (5, 0)), ("copy 5 ", "duplicate"),
            ("irecv 4 ", "swap"), ("irecv 4 ", (7, 0)), ("irecv 4 ", (8, 1)),
            ("irecv 4 ", (9, 2)), ("isend 5 ", (6, 6)), ("isend 4 ", (10, 20)),
            ("isend 5 ", "drop"), ("wait 6 ", (2, 2)), ("wait 7 ", (4, 1)),
            ("completed 6 ", "drop"), ("completed 6 ", (4, 3)),
            ("received 6 ", (7, 0)), ("received 6 ", (8, 7)), ("received 6 ", (9, 0)),
            ("received 7 ", (10, 5)), ("received 7 ", (11, 5)), ("received 7 ", "swap"),
            ("join 7 ", (5, 3)), ("join 7 ", (6, 8)),
            ("published 7 ", (3, 2)), ("published 7 ", (4, 99)),
            ("term 10 ", (3, 3)), ("term 10 ", (4, 2)), ("term 10 ", (5, 0)),
            ("term 11 ", (6, 0)), ("reduce 10 ", (3, 3)), ("reduce 10 ", (4, 1)),
            ("reduce 10 ", (5, 2)), ("reduce 10 ", (6, 19)),
            ("root 10 ", (3, 1)), ("root 11 ", (4, 21)), ("root 11 ", "duplicate")]:
        trial("protocol", 0, event(prefix, edit), n=2, protocol=True)
    trial("protocol", 7, event("reduce 10 ", "drop"), n=8, protocol=True)
    trial("protocol", 7, event("join 6 ", "drop"), n=8, protocol=True)
    trial("protocol", 7, event("reduce 11 ", (6, 1)), n=8, protocol=True)
    trial("protocol", 7, lambda lines: lines[:-1] + ["root 10 4 0 21", "end"], n=8, protocol=True)
    trial("protocol", 0, event("copy 4 ", "drop"), n=1, protocol=True)
    trial("protocol", 1, event("LLVOS_PROTOCOL_TRACE ", (4, 1)), "different run", protocol=True)
    trial("protocol", 1, lambda lines: lines[:-1], "finalization", protocol=True)
    trial("protocol", 1, event("LLVOS_PROTOCOL_TRACE ", (0, "LLVOS_WINDOW_TRACE")),
          "wrong trace kind", protocol=True)
    trial("mixed", 0, event("memory 4 ", "swap"), protocol=True)
    trial("mixed", 0, event("root 12 ", "drop"), protocol=True)
    print(f"Rejected {rejected} damaged exchange/reduction traces", flush=True)

    rejected = 0
    for prefix, edit in [
            ("init ", "duplicate"), ("init ", (3, 4)), ("init ", (-1, 0)),
            ("comm-open ", (4, 1)), ("jit-open ", "duplicate"), ("ready ", (-1, 0)),
            ("workers ", (3, 1)), ("group ", "drop"), ("job ", (3, 1)),
            ("job-done ", "drop"), ("field 1 ", (3, 1)), ("read-loan 3 ", (-1, 1)),
            ("request ", (3, 1)), ("request ", (-1, 0)), ("request ", "swap"),
            ("map-open ", (3, 0)), ("lock ", "drop"), ("task ", (3, 7)),
            ("task-wait ", "drop"), ("domain-sync 6 ", "drop"), ("task-done ", (4, 9)),
            ("unlock ", "swap"), ("map-free ", (-1, 0)), ("arena-free ", "drop"),
            ("window 12 ", (-1, 9)), ("read-return 14 ", "swap"), ("read-return 14 ", (-1, 0)),
            ("read-return 20 ", (3, 1)), ("waited 14 ", "drop"),
            ("closed-window 16 ", (-1, 1)), ("committed ", "swap"), ("committed ", (-1, 9)),
            ("unwindow 19 ", "drop"), ("unwindow 19 ", (2, 9)), ("drop 21 ", (2, 2)),
            ("rma-open ", "drop"), ("epoch-start ", "swap"), ("epoch-end ", "drop"),
            ("rma-free ", (-1, 0)), ("drain ", (3, 1)), ("drain ", (-1, 0)),
            ("drop 28 ", "drop"), ("joined ", (3, 1)), ("joined ", (-1, 1)),
            ("comm-free ", "swap"), ("comm-free ", (-1, 0)), ("finalize ", (3, 0)),
            ("finalize ", (-1, 0)), ("finalize ", "duplicate"), ("finalized ", "drop"),
            ("finalized ", "swap"), ("jit-free ", "drop")]:
        trial("lifetime", 0, event(prefix, edit), lifetime=True)
    # The stable subsequence is unchanged. Only the progress intervals
    # and request-slot ledger can distinguish these corruptions.
    for edit, reason in [
            ("drop", "unbalanced"), ("duplicate", "unbalanced"), ("swap", "retirement"),
            ((1, 7), "retirement"), ((2, 2), "retirement"), ((4, 0), "retirement"),
            ((5, 5), "retirement")]:
        trial("protocol", 0, event("retired 6 ", edit), reason, n=2, lifetime=True)
    trial("lifetime", 6, event("rma-free ", "drop"), n=7, lifetime=True)
    trial("lifetime", 1, event("init ", (5, 0)), "thread mismatch", lifetime=True)
    trial("lifetime", 1, event("LLVOS_LIFETIME_TRACE ", (4, 1)), "different run", lifetime=True)
    trial("lifetime", 2, lambda lines: lines[:-1], "finalization", lifetime=True)
    trial("lifetime", 2, lambda lines: lines[:2] + ["{}"] + lines[3:],
          "program image", lifetime=True)
    _, error = run([compiler, "--check-lifetime-trace", directory / "lifetime.llo", 3,
                    traces / "lifetime-3", "--rejected"], success=False)
    check("local votes" in error, error)
    print(f"Rejected {rejected} damaged lifetime traces and a false rejection", flush=True)

    # Both families pass independently. Joint verification also binds the
    # two families to one run and one shared-domain map.
    for name, reason in (("mixed", "different runs"), ("shared-commit", "different domain maps")):
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            shutil.copytree(traces / f"{name}-2", tmp, dirs_exist_ok=True)
            for path in Path(tmp).glob("*.llvproto"):
                lines = path.read_text().splitlines()
                if name == "mixed":
                    lines[0] = lines[0].rsplit(" ", 1)[0] + " 1"
                else:
                    lines[1] = "[0,1]" if json.loads(lines[1]) == [0, 0] else "[0,0]"
                path.write_text("\n".join(lines) + "\n")
            args = [directory / f"{name}.llo", 2, tmp]
            run([compiler, "--check-protocol-trace", *args])
            run([compiler, "--check-window-trace", *args])
            _, error = run([compiler, "--check-traces", *args], success=False)
            check(reason in error, error)
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        shutil.copytree(traces / "lifetime-3", tmp, dirs_exist_ok=True)
        args = [directory / "lifetime.llo", 3, tmp]
        for path in Path(tmp).glob("*.llvlife"):
            lines = path.read_text().splitlines()
            lines[0] = lines[0].rsplit(" ", 1)[0] + " 1"
            path.write_text("\n".join(lines) + "\n")
        run([compiler, "--check-traces", *args])
        run([compiler, "--check-lifetime-trace", *args])
        _, error = run([compiler, "--check-traces", *args, "--lifetime"], success=False)
        check("different runs" in error, error)
    print("Rejected inconsistent launch and domain metadata across trace families", flush=True)


def main():
    check_streams()
    parser = argparse.ArgumentParser()
    parser.add_argument("--mpiexec", type=Path, required=True)
    parser.add_argument("--llvos", type=Path, default=ROOT / ".lake/build/bin/llvos_model_tests")
    parser.add_argument("--config", type=Path, default=ROOT / "build/native/tests/model/llvos.link")
    parser.add_argument("--llvm-as", type=Path, required=True)
    args = parser.parse_args()
    compiler = args.llvos.absolute()
    launcher = args.mpiexec.absolute()
    assembler = args.llvm_as.absolute()
    env = dict(os.environ, LLVOS_LINK_CONFIG=str(args.config.absolute()))
    # Keep developer tools off the execution path. The launcher may need its
    # own proxy binary, system utilities and the normal library loader.
    mpi_env = dict(env, LLVOS_TRACE="1", PATH=f"{launcher.parent}:/usr/bin:/bin")
    mpi_env.pop("LLVOS_ARENA_LIMIT_BYTES", None)
    mpi_env.pop("LLVOS_WINDOW_TRACE", None)
    mpi_env.pop("LLVOS_PROTOCOL_TRACE", None)
    mpi_env.pop("LLVOS_LIFETIME_TRACE", None)
    mpi_env.pop("LLVOS_HOST_TRACE", None)
    # Frozen bytes from the release, independent of the current encoder.
    fixture = ROOT / "tests/fixtures/v0.1.0"
    report, _ = run([compiler, "--check-traces", ROOT / "examples/mixed.llo", 2,
                     fixture, "--lifetime"], env=mpi_env)
    check("verified both protocols and lifetimes on 2 ranks" in report, report)
    count = 0
    totals = [0] * 4
    protocols = [0] * 7
    joint = [0] * 3
    lifetimes = [0] * 5
    with tempfile.TemporaryDirectory(prefix="llvos test ") as tmp:
        directory = Path(tmp)
        empty = directory / "empty"
        empty.mkdir()
        traces = directory / "rank traces"
        traces.mkdir()

        def program(label, source, sizes, expected=None, routes=(), total=None):
            nonlocal count
            src = directory / f"{label}.llo"
            exe = directory / label
            src.write_text(source)
            run([compiler, src, "-o", exe], env=env)
            for n in sizes:
                baseline, _ = run([compiler, "--run-ref", src, n], env=env)
                if isinstance(expected, dict):
                    pairs = [(int(site), int(value)) for site, value in
                             re.findall(r"site=(\d+) result=(\d+)", baseline)]
                    check(sorted(pairs) == sorted(expected.items()),
                          f"{label} wrong element or multiplicity {pairs}")
                elif expected is not None:
                    values = sorted(map(int, re.findall(r"result=(\d+)", baseline)))
                    check(values == sorted(expected), f"{label} unexpected baseline {values}")
                ir, _ = run([compiler, "--emit-llvm", src, n, n - 1], env=env)
                module = directory / "inspection.ll"
                module.write_text(ir)
                run([assembler, module, "-o", os.devnull])
                module.unlink()
                record = "borrow.window" in source or label == "hello"
                flow = ("iexchange" in source or "reduce.add" in source or "spawn" in source
                        or label.startswith("split-"))
                capture = traces / f"{label}-{n}"
                capture.mkdir()
                job = dict(mpi_env, LLVOS_LIFETIME_TRACE=str(capture))
                if label == "lifetime":
                    job["LLVOS_HOST_TRACE"] = str(capture)
                if record:
                    job["LLVOS_WINDOW_TRACE"] = str(capture)
                if flow:
                    job["LLVOS_PROTOCOL_TRACE"] = str(capture)
                out, log = run([launcher, "-np", n, exe], cwd=empty, env=job)
                check(rows(out) == rows(baseline), f"{label}/{n}\n{out}\n!=\n{baseline}\n{log}")
                if label.startswith("split-"):
                    check(rows(out) == {(1 % n, 1): [(4, 8), (6, 14)], (0, 0): [(11, 94)]}, out)
                    if n == 3:
                        check("rank=2 arena=0 elements=0" in log, log)
                if label == "prints":
                    check(rows(out) == {(pid % n, pid): [(0, pid), (1, 5), (0, pid)]
                                        for pid in range(3)}, out)
                check("LLVOS MPI 5.0" in log, f"version check missing: {log}")
                report, _ = run([compiler, "--check-lifetime-trace", src, n, capture], env=env)
                result = re.fullmatch(
                    r"verified success on (\d+) ranks, (\d+) events, (\d+) resources, "
                    r"(\d+) requests, (\d+) finalizations\n", report)
                check(result and int(result[1]) == n and int(result[5]) == n, report)
                stats = list(map(int, result.groups()))
                for i, value in enumerate(stats):
                    lifetimes[i] += value
                if label == "protocol":
                    local = sum(i % n == ((i + 1) % 7) % n for i in range(7))
                    check(stats[3] == 4 * (7 - local), report)
                for path in capture.glob("*.llvlife"):
                    check((path.stat().st_mode & 0o077) == 0, "non-private lifetime trace")
                    if label == "lifetime":
                        readers = [line.split()[3:] for line in path.read_text().splitlines()
                                   if line.startswith(("read-loan ", "read-return "))]
                        check(readers == [["0", "1"], ["0", "2"], ["0", "1"], ["0", "0"]], readers)
                    with path.open() as stream:
                        header = stream.readline().split()[1:]
                    for suffix in (".llvproto", ".llvtrace", ".llvhost"):
                        other = path.with_suffix(suffix)
                        if other.exists():
                            with other.open() as stream:
                                check(stream.readline().split()[1:] == header, "different launches")
                if n > 1:
                    for route in routes:
                        check(f"route={route}" in log, f"{label}/{n} missing {route}\n{log}")
                if total is not None:
                    parts = [int(x) for x in re.findall(r"arena=\d+ elements=(\d+)", log)]
                    check(len(parts) == n and sum(parts) == total, f"{label}/{n} packing {parts}")
                    if n > 1:
                        check(max(parts) < total, f"{label}/{n} full replica {parts}")
                if record:
                    report, _ = run([compiler, "--check-window-trace", src, n, capture], env=env)
                    verified = re.fullmatch(
                        r"verified (\d+) ranks, (\d+) events, (\d+) snapshots, (\d+) owner updates\n",
                        report)
                    check(verified and int(verified[1]) == n, report)
                    stats = list(map(int, verified.groups()))
                    if label == "epochs":
                        check(stats[2:] == [13, 21], report)
                    if label == "hello":
                        check(stats[1:] == [0, 0, 0], report)
                    for i, value in enumerate(stats):
                        totals[i] += value
                    for path in capture.glob("*.llvtrace"):
                        check((path.stat().st_mode & 0o077) == 0, "non-private application trace")
                if flow:
                    report, _ = run([compiler, "--check-protocol-trace", src, n, capture], env=env)
                    result = re.fullmatch(
                        r"verified (\d+) ranks, (\d+) events, (\d+) local copies, (\d+) messages, "
                        r"(\d+) joins, (\d+) MPI_Reduce calls, (\d+) terms\n", report)
                    check(result and int(result[1]) == n, report)
                    stats = list(map(int, result.groups()))
                    if label == "protocol":
                        local = 2 * sum(i % n == ((i+1) % 7) % n for i in range(7))
                        check(stats[2:] == [local, 14-local, 4*n, 2*n, 14], report)
                    elif label == "pipeline":
                        local = 4 * int(256 % n == 0)
                        check(stats[2:] == [local, 4*257-local, 6*n, 3*n, 3*257], report)
                    for i, value in enumerate(stats):
                        protocols[i] += value
                    for path in capture.glob("*.llvproto"):
                        check((path.stat().st_mode & 0o077) == 0, "non-private protocol trace")
                        if record:
                            with path.open() as a, path.with_suffix(".llvtrace").open() as b:
                                check(a.readline().split()[1:] == b.readline().split()[1:],
                                      "Window and protocol streams must share one launch identity")
                if record and flow:
                    report, _ = run([compiler, "--check-traces", src, n, capture], env=env)
                    result = re.fullmatch(
                        r"verified both protocols on (\d+) ranks, (\d+) field uses?, "
                        r"(\d+) linked snapshots\n", report)
                    check(result and int(result[1]) == n, report)
                    joint[0] += 1
                    joint[1] += int(result[2])
                    joint[2] += int(result[3])
                    if label in ("mixed", "mixed-root"):
                        wanted = (1, 5) if label == "mixed" else (2, 6)
                        check((int(result[2]), int(result[3])) == wanted, report)
                    if label == "lifetime":
                        check((int(result[2]), int(result[3])) == (2, 6), report)
                        # The local CTest stays a control, even with many ranks.
                        hosts = list(capture.glob("*.llvhost"))
                        check(len(hosts) == n and all((p.stat().st_mode & 0o077) == 0 for p in hosts),
                              "missing or non-private host record")
                        _, error = run([compiler, "--check-multihost-traces", src, n, capture],
                                       env=env, success=False)
                        check("at least two distinct hosts" in error or "missing boot bytes" in error,
                              error)
                    report, _ = run([compiler, "--check-traces", src, n, capture, "--lifetime"],
                                    env=env)
                    batches = sum(line.startswith("retired ") for path in capture.glob("*.llvlife")
                                  for line in path.read_text().splitlines())
                    check(f"lifetimes on {n} ranks, {batches} completed request batches" in report,
                          report)
                check(not any(empty.iterdir()), "unexpected files on the execution host")
                count += 1
            print(f"{label} passed at {sizes}", flush=True)

        def read(name):
            return (ROOT / name).read_text()

        memory = read("examples/memory.llo")
        shared = read("examples/shared.llo")
        program("hello", read("examples/hello.llo"), [1, 2, 3])
        program("original", read("concept/squares.llo"), [1, 2, 3])
        program("ring", read("examples/ring.llo"), [1, 2, 3, 4], [37, 1, 2, 5, 10, 17, 26, 98])
        program("reduce", read("examples/reduce.llo"), [1, 2, 3], [385])
        protocol_sizes = [1, 2, 3, 8]
        program("protocol", read("examples/protocol.llo"), protocol_sizes,
                list(range(7)) + list(range(100, 107)) + [21, 721])
        for n in protocol_sizes:
            check_protocol(compiler, directory / "protocol.llo", n, env)
        mixed = read("examples/mixed.llo")
        program("mixed", mixed, [1, 2, 3, 7], [10, 60])
        program("lifetime", read("examples/lifetime.llo"), [1, 2, 3, 7], [45, 120],
                ["shared", "messages", "rma"])
        mixed_root = mixed.replace("  close %updates", """  %root = borrow.window add %dx on 0
  window.add i64 %sum to %root
  close %root
  close %updates""")
        program("mixed-root", mixed_root, [1, 2, 3, 7], [10, 120])
        # Same-valued inputs on both labeled edges. The first exchange is
        # discarded, the second is reduced without printing the result.
        equal = """system @cells = ring %size
define llo @boot() {
  %a = spawn @identity(i64 18446744073709551615) on all
  %x = wait %a
  %next = iexchange i64 %x to next
  %prev = iexchange i64 %x to prev
  %y = wait %prev
  %single = spawn @identity(i64 9) on 0
  %one = wait %single
  %sum = reduce.add i64 %y
  wait %next
  release %x
  ret void
}
"""
        program("equal", equal, [1, 2, 4])
        # Hundreds of same-tag requests per peer. The CPU task may drive
        # Testall on any pending group. A dependent exchange is issued
        # before all three original tickets have been consumed.
        pipeline = """system @links = ring 257
define i64 @shift(i64 %v) {
  %r = add i64 %v, 100
  ret i64 %r
}
define llo @boot() {
  %a = spawn @identity(i64 %pid) on all
  %b = spawn @shift(i64 %pid) on all
  %x = wait %a
  %y = wait %b
  %first = iexchange i64 %x to next
  %second = iexchange i64 %y to prev
  %third = iexchange i64 %y to next
  %scratch = alloc i64 131072 across all
  %fill = launch @fill(i64 3) write %scratch
  wait %fill
  release %scratch
  %back = wait %second
  %fourth = iexchange i64 %back to next
  %one = wait %first
  %roundtrip = wait %fourth
  %last = wait %third
  release %x
  release %y
  release %back
  %s1 = reduce.add i64 %one
  %s2 = reduce.add i64 %roundtrip
  %s3 = reduce.add i64 %last
  print i64 %s1
  print i64 %s2
  print i64 %s3
  ret void
}
"""
        program("pipeline", pipeline, [2, 3], [32896, 58596, 58596])
        # Both reductions have identical MPI signatures. Reversing their
        # logical operands on one rank used to produce two silent 11s.
        order_a = """define llo @boot() {
  %a = spawn @identity(i64 1) on all
  %b = spawn @identity(i64 10) on all
  %x = wait %a
  %y = wait %b
  %first = reduce.add i64 %x
  %second = reduce.add i64 %y
  print i64 %first
  print i64 %second
  ret void
}
"""
        order_b = order_a.replace("%first = reduce.add i64 %x", "%first = reduce.add i64 %y")
        order_b = order_b.replace("%second = reduce.add i64 %y", "%second = reduce.add i64 %x")
        program("order-a", order_a, [2], [2, 20])
        program("order-b", order_b, [2], [20, 2])
        program("memory", memory, [1, 2, 3], [8, 14, 72], ["local", "messages"], 8)
        # A wait without a destination prints and releases its result. A
        # stored field may be printed twice, including after another wait.
        program("prints", """system @clients = ring 3
define llo @boot() {
  %a = spawn @identity(i64 %pid) on all
  %x = wait %a
  print i64 %x
  %b = spawn @identity(i64 5) on all
  wait %b
  print i64 %x
  release %x
  ret void
}
""", [1, 2, 4])
        split = read("examples/split.llo")
        before = split.replace("  wait %a\n", "")
        wrong = split.replace("  wait %b\n", "").replace("  wait %a\n", "  wait %b\n")
        for label, source in (("early", before), ("wrong", wrong)):
            bad = directory / f"{label}.llo"
            bad.write_text(source)
            _, error = run([compiler, "--check", bad], env=env, success=False)
            check("wait %a" in error, error)
        for route in ("rma", "messages", "shared"):
            forced, edits = re.subn(r"(borrow\.window (?:read|write) [^\n]+ on [01])\n",
                                    rf"\1 via {route}\n", split)
            check(edits == 4, "expected three reads and one write")
            if route == "shared":
                forced = forced.replace("alloc i64", "alloc.shared i64")
            for order in ("forward", "reverse"):
                source = forced if order == "forward" else forced.replace(
                    "  close %updates\n  close %extra", "  close %extra\n  close %updates")
                check((source == forced) == (order == "forward"), order)
                program(f"split-{route}-{order}", source, [1, 2, 3], [8, 14, 94],
                        [route, "local", "messages"], 8)
        # Non-sibling merge, identical reads and a deferred additive return.
        program("ownership", read("examples/ownership.llo"), [1, 2, 3, 7], {6: 20, 12: 82})
        program("shared", shared, [1, 2, 3], [154], ["shared", "local"], 17)

        def disagree(first, second):
            nonlocal count
            out, err = run([launcher, "-n", 1, directory / first, ":",
                            "-n", 1, directory / second], cwd=empty, env=mpi_env, success=False)
            check(not out and "inconsistent global program" in err,
                  f"expected rejection before user code for {first} and {second}\n{out}\n{err}")
            count += 1

        disagree("order-a", "order-b")
        # Different lengths and shared-memory flags must be handled before
        # the conditional MPI_Comm_split_type, in both root orders.
        disagree("shared", "hello")
        disagree("hello", "shared")
        # Force several image broadcasts. Only a late worker operand differs.
        padding = "".join(f"  %p{i} = add i64 %x, 0\n" for i in range(512))
        for value in [1, 2]:
            worker = "define i64 @long(i64 %x) {\n" + padding + f"  ret i64 {value}\n}}\n"
            source = worker + order_a.replace("@identity(i64 1)", "@long(i64 1)")
            program(f"long-{value}", source, [2], [2 * value, 20])
        disagree("long-1", "long-2")
        print("Coordinated image and collective-order rejection passed", flush=True)
        cotangent = read("examples/cotangent.llo")
        program("cotangent", cotangent, [1, 2, 3, 5, 6], [24, 48], ["messages"], 6)
        reversed_epoch = cotangent.replace("  close %many\n", "").replace(
            "  close %extra", "  close %extra\n  close %many")
        program("reverse-commit", reversed_epoch, [2, 3], [24, 48], ["messages"], 6)
        shared_epoch = cotangent.replace("alloc i64", "alloc.shared i64")
        program("shared-commit", shared_epoch, [2, 3], [24, 48], ["messages", "shared"], 6)
        repeated = cotangent.replace("window.add i64 %deltas to %many",
            "window.add i64 %pid to %many\n  window.add i64 1 to %many")
        program("many-add", repeated, [1, 2, 3], [34, 68], ["messages"], 6)
        epochs = read("examples/epochs.llo")
        epoch_sizes = [1, 2, 3, 5, 7]
        program("epochs", epochs, epoch_sizes, [391, 194], ["messages", "rma"])
        for n in epoch_sizes:
            check_windows(compiler, directory / "epochs.llo", n, env)
        print("Window endpoints and LLVM descriptors agree with the owner map", flush=True)
        # Observe each element separately to catch correct sums at wrong owners.
        reads = "".join(
            f"  %w{i} = borrow.window read %dx from {i} count 1 on 0 via messages\n"
            f"  %v{i} = window.sum i64 %w{i}\n  close %w{i}\n  print i64 %v{i}\n"
            for i in range(7))
        per_word = epochs.replace("  release %dx", reads + "  release %dx")
        expected_sites = {8: 391, 10: 194}
        expected_sites.update({12 + 2*i: x for i, x in enumerate([0, 70, 69, 80, 80, 81, 11])})
        program("epoch-words", per_word, [2, 3, 7], expected_sites)
        ordinary = shared.replace("alloc.shared", "alloc")
        for route in ["rma", "messages"]:
            forced = ordinary.replace(" on 1\n", f" on 1 via {route}\n")
            forced = forced.replace(" on 4\n", f" on 4 via {route}\n")
            program(f"put-{route}", forced, [2, 3], [154], [route], 17)
        for m in [1, 2, 7]:
            stencil = read("examples/stencil.llo").replace("ring 7", f"ring {m}")
            program(f"stencil-{m}", stencil, [1, 2, 3])
        # A single remote shard crosses the native 65,536-element chunk limit.
        large = """system @cells = ring 3
define llo @boot() {
  %data = alloc i64 210001 across all
  %task = launch @square(i64 %index) write %data
  wait %task
  %w = borrow.window read %data on 0
  %sum = window.sum i64 %w
  print i64 %sum
  close %w
  release %data
  ret void
}
"""
        expected = sum(i * i for i in range(210001))
        program("chunked", large, [2, 3], [expected], ["rma"], 210001)
        # A nonzero exposure base, two chunks, two reads and an unprinted result.
        for route in ["rma", "messages"]:
            sliced = f"""system @cells = ring 2
define llo @boot() {{
  %data = alloc i64 131082 across all
  %w = borrow.window write %data from 2 count 65537 on 1 via {route}
  window.put i64 3 to %w
  close %w
  %v = borrow.window read %data from 2 count 65537 on 1 via {route}
  %a = window.sum i64 %v
  %b = window.sum i64 %v
  print i64 %b
  close %v
  release %data
  ret void
}}
"""
            program(f"chunk-{route}", sliced, [2], [3 * 65537], [route])
        # More logical nodes than elements. Some ranks own no bytes.
        sparse = large.replace("ring 3", "ring 5").replace("210001", "2")
        program("sparse", sparse, [3], [1], ["messages"], 2)
        # No reads or prints. Verification must still observe the last put,
        # an untouched write window and rank-dependent additive snapshots.
        silent = """system @users = ring 5
define llo @boot() {
  %data = alloc i64 23 across all
  %dst = borrow.window write %data from 1 count 19 on 2
  window.put i64 17 to %dst
  window.put i64 9 to %dst
  close %dst
  %idle = borrow.window write %data from 3 count 14 on 3
  close %idle
  %adjoint = borrow.window add %data from 2 count 15 on all
  window.add i64 %rank to %adjoint
  window.add i64 %pid to %adjoint
  close %adjoint
  release %data
  ret void
}
"""
        program("silent", silent, [1, 2, 3, 7], [], ["messages"])
        # Exercise owner accounting with far more updates than snapshots.
        large_commit = silent.replace("i64 23 across", "i64 131079 across").replace(
            "count 15 on all", "count 131075 on all")
        program("large-commit", large_commit, [3], [], ["messages"])
        print(f"Verified {len(list(traces.glob('*/rank-0.llvtrace')))} Window runs, {totals[0]} rank streams, "
              f"{totals[1]} events, {totals[2]} snapshots and {totals[3]} owner updates", flush=True)
        print(f"Verified {len(list(traces.glob('*/rank-0.llvproto')))} protocol runs, "
              f"{protocols[0]} rank streams, {protocols[1]} events, {protocols[2]} copies, "
              f"{protocols[3]} messages, {protocols[4]} joins, {protocols[5]} MPI_Reduce calls "
              f"and {protocols[6]} terms", flush=True)
        print(f"Verified {joint[0]} joint runs, {joint[1]} field uses and {joint[2]} linked snapshots",
              flush=True)
        print(f"Verified {len(list(traces.glob('*/rank-0.llvlife')))} lifetime runs, "
              f"{lifetimes[0]} rank streams, {lifetimes[1]} events, {lifetimes[2]} resources, "
              f"{lifetimes[3]} requests and {lifetimes[4]} finalizations", flush=True)
        check_trace_rejection(compiler, directory, traces)

        # A preparation failure on a single rank must prevent entry on all
        # ranks. Never truncate the file that caused the failure.
        for name, key, suffix in (("epochs", "LLVOS_WINDOW_TRACE", ".llvtrace"),
                                  ("protocol", "LLVOS_PROTOCOL_TRACE", ".llvproto"),
                                  ("shared", "LLVOS_LIFETIME_TRACE", ".llvlife"),
                                  ("lifetime", "LLVOS_HOST_TRACE", ".llvhost")):
            occupied = directory / f"occupied-{name}"
            occupied.mkdir()
            marker = occupied / f"rank-1{suffix}"
            marker.write_text("previous run\n")
            record = {**mpi_env, key: str(occupied)}
            if suffix == ".llvhost":
                record["LLVOS_LIFETIME_TRACE"] = str(occupied)
            out, error = run([launcher, "-np", 3, directory / name], cwd=empty,
                             env=record, success=False)
            check(not out and "rank 1 preparation failed" in error and
                  marker.read_text() == "previous run\n", error)
            if suffix == ".llvhost":
                # Other hosts can have complete profiles on a veto. A stale
                # rank still invalidates the family even if shutdown is valid.
                run([compiler, "--check-lifetime-trace", directory / "lifetime.llo",
                     3, occupied, "--rejected"])
                _, error = run([compiler, "--check-multihost-traces", directory / "lifetime.llo",
                                3, occupied, "--rejected"], success=False)
                check("missing trace header" in error or "unknown trace format" in error, error)
            elif suffix == ".llvlife":
                _, error = run([compiler, "--check-lifetime-trace", directory / "shared.llo",
                                3, occupied, "--rejected"], success=False)
                check("missing trace header" in error or "unknown trace format" in error, error)
            else:
                for path in occupied.glob(f"*{suffix}"):
                    check(not path.read_text().endswith("end\n"), "failed run recorded as complete")
            # Mixed modes must be rejected before conditional collectives.
            modes = directory / f"modes-{name}"
            modes.mkdir()
            out, error = run([launcher, "-np", 1, "/usr/bin/env", f"{key}={modes}",
                              directory / name, ":", "-np", 1, directory / name],
                             cwd=empty, env=mpi_env, success=False)
            check(not out and "trace mode" in error and not any(modes.iterdir()), error)
            # With tracing disabled, the same binary still runs without a file.
            out, _ = run([launcher, "-np", 3, directory / name], cwd=empty, env=mpi_env)
            baseline, _ = run([compiler, "--run-ref", directory / f"{name}.llo", 3], env=env)
            check(rows(out) == rows(baseline) and not any(empty.iterdir()), "untraced control failed")
            count += 3

        # The Window format predates ABI 3. Allow a complete legacy family
        # offline, reject mixed generations and reject legacy protocol images.
        legacy = directory / "legacy"
        legacy.mkdir()
        for name, suffix in (("epochs", ".llvtrace"), ("protocol", ".llvproto")):
            for path in (traces / f"{name}-3").glob(f"*{suffix}"):
                lines = path.read_text().splitlines()
                image = json.loads(lines[2])
                check(image["version"] == 9, "expected ABI 9")
                # Reconstruct exactly the three fields of adapter 2 even if
                # the current Program schema acquires more optional fields.
                old = {k: image["program"][k] for k in ("layout", "workers", "ops")}
                lines[2] = json.dumps({"version": 2, "program": old}, sort_keys=True,
                                      separators=(",", ":"))
                (legacy / path.name).write_text("\n".join(lines) + "\n")
        old = [compiler, "--check-window-trace", directory / "epochs.llo", 3, legacy]
        run(old)
        _, error = run(old, env=dict(env, LLVOS_PLACEMENT="0,1,2,0,1"), success=False)
        check("different program image" in error, error)
        shutil.copyfile(traces / "epochs-3/rank-2.llvtrace", legacy / "rank-2.llvtrace")
        _, error = run(old, success=False)
        check("different image version" in error, error)
        _, error = run([compiler, "--check-protocol-trace", directory / "protocol.llo", 3, legacy],
                       success=False)
        check("different program image" in error, error)

        # A full pre-grid run can be replayed. Keeping the run identifier
        # while changing only one family to ABI 9 must fail. lifetime.llo
        # forces RMA so its routes also match the older policy.
        archived = directory / "abi3"
        archived.mkdir()
        for path in (traces / "lifetime-3").glob("*.llv*"):
            payload = path.read_text().replace('"version":9}', '"version":3}')
            (archived / path.name).write_text(payload)
        replay = [compiler, "--check-traces", directory / "lifetime.llo", 3, archived, "--lifetime"]
        run(replay)
        for path in (traces / "lifetime-3").glob("*.llvtrace"):
            shutil.copyfile(path, archived / path.name)
        _, error = run(replay, success=False)
        check("different runs" in error, error)

        # The allocation needs 64 bytes in total. Each rank may hold only 32.
        def check_rejection(name, n, capture, expected_votes, failure="local votes"):
            args = [compiler, "--check-lifetime-trace", directory / f"{name}.llo", n, capture]
            report, _ = run(args + ["--rejected"])
            check("verified coordinated rejection" in report and f"{n} finalizations" in report,
                  report)
            _, error = run(args, success=False)
            check(failure in error, error)
            for rank, vote in enumerate(expected_votes):
                path = capture / f"rank-{rank}.llvlife"
                events = path.read_text().splitlines()[3:-1]
                check(f"ready 0 0 {vote} 0" in events and "workers 0 0 2" not in events, events)
                check(("jit-free 0 0" in events) == bool(vote), events)
                check(("comm-free 0 0 1" in events) == (name == "shared"), events)

        small = dict(mpi_env, LLVOS_ARENA_LIMIT_BYTES="32")
        refused = directory / "refused"
        refused.mkdir()
        out, error = run([launcher, "-np", 1, directory / "memory"], cwd=empty,
                         env=dict(small, LLVOS_LIFETIME_TRACE=str(refused)), success=False)
        check("needs 64 arena bytes" in error and not out, f"memory limit not enforced: {error}")
        check_rejection("memory", 1, refused, [0])
        out, _ = run([launcher, "-np", 2, directory / "memory"], cwd=empty, env=small)
        check("result=72" in out, "partitioned job must fit")
        # Rank 1 fits. Rank 0 alone rejects the job. Nobody may enter user code.
        veto = directory / "veto"
        veto.mkdir()
        uneven = dict(mpi_env, LLVOS_ARENA_LIMIT_BYTES="64", LLVOS_LIFETIME_TRACE=str(veto))
        out, error = run([launcher, "-np", 2, directory / "shared"], cwd=empty, env=uneven, success=False)
        check("rank 0 needs 80" in error and "rank 1 needs" not in error and not out,
              f"expected an asymmetric preflight rejection: {error}")
        check_rejection("shared", 2, veto, [0, 1])
        for rank, prefix, replacement, reason in [
                (0, "ready 0 0 0 0", "ready 0 0 1 0", "local votes"),
                (1, "ready 0 0 1 0", "ready 0 0 1 1", "global vote"),
                (0, "drain 0", "workers 0 0 2\ndrain 0", "workers"),
                (1, "jit-free 0 0\n", "", "jit-free")]:
            with tempfile.TemporaryDirectory(dir=directory) as tmp:
                shutil.copytree(veto, tmp, dirs_exist_ok=True)
                path = Path(tmp) / f"rank-{rank}.llvlife"
                path.write_text(path.read_text().replace(prefix, replacement))
                _, error = run([compiler, "--check-lifetime-trace", directory / "shared.llo",
                                2, tmp, "--rejected"], success=False)
                check(reason in error, (reason, error))
        count += 3
        print("Per-rank capacity and coordinated rejection passed", flush=True)

        # An agreed image can still fail binding when N is learned at launch.
        # There is no executable FinSystem plan in this case.
        late = directory / "late.llo"
        late.write_text(read("examples/hello.llo").replace("on all", "on 2"))
        run([compiler, late, "-o", directory / "late"], env=env)
        failed_bind = directory / "failed-bind"
        failed_bind.mkdir()
        out, error = run([launcher, "-np", 2, directory / "late"], cwd=empty,
                         env=dict(mpi_env, LLVOS_LIFETIME_TRACE=str(failed_bind)), success=False)
        check("outside system of size 2" in error and not out, error)
        check_rejection("late", 2, failed_bind, [0, 0], "outside system")
        count += 1
        print("Verified shutdown after a failed FinSystem binding", flush=True)

        invalid = ROOT / "tests/invalid/window-before-wait.llo"
        target = directory / "should-not-exist"
        _, error = run([compiler, invalid, "-o", target], env=env, success=False)
        check("wait %a" in error and not target.exists(), error)
        local = directory / "local.llo"
        local.write_text(memory.replace("read %left on 1", "read %left on 1 via local"))
        exe = directory / "local-only"
        run([compiler, local, "-o", exe], env=env)
        local.unlink()
        out, _ = run([launcher, "-np", 1, exe], cwd=empty, env=mpi_env)
        check("result=72" in out, "embedded plan lost its input")
        out, error = run([launcher, "-np", 2, exe], cwd=empty, env=mpi_env, success=False)
        check("cannot reach" in error and not out, f"expected coordinated preparation failure\n{error}")
        count += 2
        print(f"Passed {count} MPI launches and compile-time rejection")


if __name__ == "__main__":
    main()
