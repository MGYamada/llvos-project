#!/usr/bin/env python3
"""Check pointwise sums against four independent steps of grid adjacency."""

from pathlib import Path
import sys
import tempfile

from launch import Campaign
from native import ROOT, check, rows, run


def adjacency(periodic):
    """Scatter a pulse along each of the outgoing edges, then sum by PID."""
    fields = [[int(i == 4) for i in range(9)]]
    edges = []
    for pid in range(9):
        row, col = divmod(pid, 3)
        for direction, (r, c) in enumerate(((row-1, col), (row+1, col),
                                             (row, col-1), (row, col+1))):
            if periodic or (0 <= r < 3 and 0 <= c < 3):
                edges.append((pid, direction, (r % 3) * 3 + c % 3))
    for _ in range(4):
        moves = [[0] * 9 for _ in range(4)]
        for src, direction, dest in edges:
            moves[direction][dest] = fields[-1][src]
        fields.extend(moves)
        fields.append([a + b for a, b in zip(*moves[:2])])
        fields.append([a + b for a, b in zip(*moves[2:])])
        fields.append(list(map(sum, zip(*moves))))
    return fields, edges


def pulse(c, periodic):
    source = (ROOT / "examples/field-add.llo").read_text()
    if periodic:
        source = source.replace("grid 3 3", "grid 3 3 periodic both")
    image = c.build("periodic" if periodic else "open", source)
    fields, edges = adjacency(periodic)
    expected = [30, 25, 30, 25, 36, 25, 30, 25, 30] if periodic else [16, 0, 16, 0, 32, 0, 16, 0, 16]
    total = 256 if periodic else 96
    check((fields[-1], sum(fields[-1])) == (expected, total), fields[-1])

    for n in [1, 3, 6]:
        ranks = [pid % n for pid in range(9)]
        options = {}
        if n == 6:
            ranks = [5, 1, 5, 0, 5, 1, 0, 1, 1]  # Idle ranks 2, 3 and 4
            options["LLVOS_PLACEMENT"] = ",".join(map(str, ranks))
        out, _, capture = c.launch(image, n, **options)
        wanted = {(r, pid): [(28, expected[pid])] for pid, r in enumerate(ranks)}
        wanted[ranks[0], 0].append((29, total))
        check(rows(out) == wanted, (out, wanted))

        for rank in range(n):
            local = [pid for pid, r in enumerate(ranks) if r == rank]
            protocol = (capture / f"rank-{rank}.llvproto").read_text().splitlines()[3:-1]
            life = (capture / f"rank-{rank}.llvlife").read_text().splitlines()[3:-1]
            published = [tuple(map(int, s.split()[2:])) for s in protocol if s.startswith("published ")]
            values = [(i, pid, f[pid]) for i, f in enumerate(fields) for pid in local]
            check(published == values, (rank, published, values))

            adds = [s.split() for s in life if s.startswith("field-add ")]
            check(len(adds) == 12, adds)
            for _, step, dest, left, right in adds:
                check(f"field {step} {dest} {len(local)}" in life, life)
                activity = [s for s in protocol if s.split()[1] == step]
                check(activity == [f"published {step} {dest} {pid} {fields[int(dest)][pid]}"
                                   for pid in local], activity)
            # Only the shifts send data, even with irregular local ownership.
            remote = sum(ranks[src] == rank and ranks[dst] != rank for src, _, dst in edges)
            for kind in ("isend ", "irecv "):
                check(sum(s.startswith(kind) for s in protocol) == 4 * remote, (rank, kind))

        if n == 1:
            # Integer field.add existed in adapter 5 and was absent from 4.
            sources = {p: p.read_text() for p in capture.glob("rank-0.llv*")}
            for version in (5, 4):
                for trace, text in sources.items():
                    check('"version":7}' in text, text)
                    trace.write_text(text.replace('"version":7}', '"version":%d}' % version))
                _, err = run([c.compiler, "--check-traces", image[0], n, capture, "--lifetime"],
                             env=c.settings(**options), success=version == 5)
                if version == 4:
                    check("different program image" in err, err)
        if n == 6:
            # Change one final component while preserving its logical PID.
            trace = capture / "rank-5.llvproto"
            events = trace.read_text().splitlines()
            index = next(i for i, s in enumerate(events)
                         if s.startswith("published ") and s.split()[2:4] == ["28", "0"])
            events[index] = events[index].rsplit(" ", 1)[0] + " 42"
            trace.write_text("\n".join(events) + "\n")
            _, err = run([c.compiler, "--check-traces", image[0], n, capture, "--lifetime"],
                         env=c.settings(**options), success=False)
            check("rank 5" in err and "published" in err, err)


def wrap(c):
    image = c.build("wrap", """system @s = ring 3
define llo @boot() {
  %job = spawn @identity(i64 18446744073709551615) on all
  %a = wait %job
  %t = iexchange i64 %a to next
  %b = field.add i64 %a, %a
  %next = wait %t
  %v = field.add i64 %next, %b
  print i64 %a
  print i64 %v
  ret void
}
""")
    out, _, _ = c.launch(image, 2)
    check(rows(out) == {(pid % 2, pid): [(0, 2**64-1), (3, 2**64-3)] for pid in range(3)}, out)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="llvos-field-add-") as tmp:
        campaign = Campaign(Path(tmp), *map(Path, sys.argv[1:]))
        pulse(campaign, False)
        pulse(campaign, True)
        wrap(campaign)
        print(f"Passed {campaign.count} MPI launches with pointwise sums and lifetime replay")
