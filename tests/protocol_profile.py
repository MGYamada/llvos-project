#!/usr/bin/env python3
"""Compare adapter observations with independent PMPI calls on real ranks."""

from collections import Counter
import os
from pathlib import Path
import struct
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


FP_SOURCE = """llo 1
system @links = ring 31

define float @single(i64 %i) {
  %x = uitofp i64 %i to float
  ret float %x
}

define double @double(i64 %i) {
  %j = add i64 %i, 100
  %x = uitofp i64 %j to double
  ret double %x
}

define kernel @fill.each(write i64 %dst) {
  %absolute = add i64 %dst.base, %index
  %result = call i64 @fill(i64 %absolute)
  store i64 %result to %dst
  ret void
}

define llo @boot() {
  %a = spawn @single(i64 %pid) on all
  %b = spawn @double(i64 %pid) on all
  %x = wait %a
  %y = wait %b
  %tmp = alloc i64 1048576 across all
  %first = iexchange float %x to next
  %second = iexchange double %y to next
  %busy = launch @fill.each(%tmp)
  wait %busy
  release %tmp
  %right = wait %second
  %left = wait %first
  %sum1 = reduce.fadd float %left
  %sum2 = reduce.fadd double %right
  print float %sum1
  print double %sum2
  ret void
}
"""


def events(path):
    for line in path.read_text().splitlines()[3:-1]:
        kind, *fields = line.split()
        yield (kind, *map(int, fields))


def fp_calls(protocol, lifetime):
    """Use protocol records for payloads and lifetime records for MPI timing.

    A slot belongs to one (ticket, stride) vector. Stride zero identifies
    an exchange. MPI_Testall may complete that vector during the CPU wait,
    well before the protocol publishes its statuses at the explicit wait.
    """
    posts, results, completions, joins = {}, {}, {}, {}
    issued, received = Counter(), Counter()
    for kind, step, ticket, *args in protocol:
        if kind in ("irecv", "isend", "received", "fp-irecv", "fp-isend", "fp-received"):
            if kind.startswith("fp-"):
                kind = kind[3:]
                stride, left, right, peer, tag, count, ty, index, *payload = args
                check(tag == 4 and right == left + stride, args)
            else:
                _, _, left, right, peer, tag, count, *payload, ty = args
                stride, index = 0, None
                check(tag == 0, args)
                if kind == "received":
                    payload.pop()  # issue step
            width = {1: 32, 2: 64}[ty]
            key = ticket, stride
            slot = (received if kind == "received" else issued)[key]
            check(index is None or index == slot, (ticket, args))
            wire = f"{peer} {tag} {count} {width}"
            if kind == "received":
                ordinal, post = posts[key, slot]
                check(post == f"irecv {wire}", (post, args))
                bits, = payload
                results[key, slot] = f"received {ordinal} {wire} {bits}"
                received[key] += 1
            else:
                post = f"{kind} {wire}"
                if kind == "isend":
                    bits, = payload
                    post += f" {bits}"
                    results[key, slot] = f"sent {len(posts)}"
                posts[key, slot] = len(posts), post
                issued[key] += 1
        elif kind in ("completed", "fp-completed"):
            key = ticket, args[0] if kind == "fp-completed" else 0
            check(key not in completions and issued[key] == args[1], (key, args))
            completions[key] = args[1]
        elif kind == "join":
            joins[step, ticket] = f"join {args[2]} {args[3]}"

    calls = []
    posted = 0
    for kind, step, ticket, *args in lifetime:
        if kind in ("request", "fp-request"):
            stride, slot = args[:2] if kind == "fp-request" else (0, args[0])
            ordinal, post = posts[(ticket, stride), slot]
            check(ordinal == posted, (ticket, args))
            calls.append(post)
            posted += 1
        elif kind in ("retired", "fp-retired"):
            if kind == "fp-retired":
                stride, count, cleared = args
                blocking = 1
            else:
                count, blocking, cleared = args
                stride = 0
            key = ticket, stride
            check(completions.pop(key) == count == cleared, (key, args))
            calls.append(f"completed {count} {blocking}")
            calls.extend(results[key, i] for i in range(count))
        elif kind == "field" and (step, ticket) in joins:
            calls.append(joins.pop((step, ticket)))
        elif kind == "task-done":
            calls.append(f"join {args[0]} {args[1]}")
    check(not joins and not completions and posted == len(posts), (joins, completions, posted))
    return calls


def expected_sends(rank, ranks):
    """Independent ring and tree oracle. These integer sums fit both precisions."""
    calls = []
    size = len(ranks)

    def send(src, dst, tag, width, value):
        if ranks[src] == rank and ranks[dst] != rank:
            bits = int.from_bytes(struct.pack(">f" if width == 32 else ">d", value), "big")
            calls.append(f"isend {ranks[dst]} {tag} 1 {width} {bits}")

    for width, bias in [(32, 0), (64, 100)]:
        for pid in range(size):
            send(pid, (pid + 1) % size, 0, width, pid + bias)
    for width, bias in [(32, 0), (64, 100)]:
        values = [(pid - 1) % size + bias for pid in range(size)]
        stride = 1
        while stride < size:
            for left in range(0, size - stride, 2 * stride):
                right = left + stride
                send(right, left, 4, width, values[right])
                values[left] += values[right]
            stride *= 2
    return calls


def floating_ranks(n):
    # Alternation gives 15 incoming messages per exchange on each rank.
    # Parity of the PID's set bits puts every tree pair on different ranks
    # at every stride. Rank 1 is idle and rank 2 owns the root.
    check(n in (2, 3), n)
    if n == 2:
        return [i % 2 for i in range(31)]
    return [2 if bin(i).count("1") % 2 == 0 else 0 for i in range(31)]


def check_floating(capture, n):
    """Check the same 31-PID protocol on one host or two Linux guests."""
    ranks = floating_ranks(n)
    early = 0
    for rank in range(n):
        protocol = list(events(capture / f"rank-{rank}.llvproto"))
        stages = [e[4:6] for e in protocol if e[0] == "fp-stage"]
        check(stages == [(ty, 1 << i) for ty in (1, 2) for i in range(5)], stages)
        expected = fp_calls(protocol, events(capture / f"rank-{rank}.llvlife"))
        actual = (capture / f"rank-{rank}.pmpi").read_text().splitlines()
        check(actual == expected, (rank, actual, expected))
        sends = [line for line in actual if line.startswith("isend ")]
        wanted = expected_sends(rank, ranks)
        check(sends == wanted, (rank, sends, wanted))
        early += sum(line.startswith("completed ") and line.endswith(" 0") for line in actual)
    return early


def floating(compiler, launcher, directory, env):
    source, exe = directory / "fp.llo", directory / "fp"
    source.write_text(FP_SOURCE)
    run([compiler, source, "-o", exe], env=env)
    for n in (2, 3):
        ranks = floating_ranks(n)
        capture = directory / f"fp-{n}"
        capture.mkdir()
        job = dict(env, LLVOS_TEST_PROTOCOL="fp", LLVOS_PLACEMENT=",".join(map(str, ranks)),
                   LLVOS_PROTOCOL_TRACE=str(capture), LLVOS_WINDOW_TRACE=str(capture),
                   LLVOS_LIFETIME_TRACE=str(capture))
        reference, _ = run([compiler, "--run-ref", source, n], env=job)
        out, _ = run([launcher, "-np", n, exe], cwd=directory, env=job)
        check(rows(out) == rows(reference), (out, reference))
        run([compiler, "--check-traces", source, n, capture, "--lifetime"], env=job)
        early = check_floating(capture, n)
        print(f"PMPI matched float/double exchanges and five reduction stages at N={n}, "
              f"{early} early completions", flush=True)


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
            check(rows(reference) == {(0, 0): [(4, 21)]}, reference)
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
        floating(compiler, launcher, directory, env)


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
