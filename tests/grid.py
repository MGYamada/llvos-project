#!/usr/bin/env python3
"""Independent Cartesian oracle for checked slots, LLVM and native MPI."""

import json
from pathlib import Path
import re
import sys
import tempfile

from launch import Campaign
from native import ROOT, check, rows, run


DIRECTIONS = (("north", -1, 0), ("south", 1, 0), ("west", 0, -1), ("east", 0, 1))


def check_grid(c, image, extent, periodic, n, placement=None):
    height, width = extent
    size = height * width
    ranks = placement or [pid % n for pid in range(size)]
    options = {"LLVOS_PLACEMENT": ",".join(map(str, ranks))} if placement else {}
    env = c.settings(**options)

    def neighbor(pid, dr, dc):
        r, col = divmod(pid, width)
        r += dr
        col += dc
        if periodic in ("rows", "both"):
            r %= height
        if periodic in ("cols", "both"):
            col %= width
        if 0 <= r < height and 0 <= col < width:
            return r * width + col
        return None

    def peer(pid, other):
        if other is not None and ranks[pid] != ranks[other]:
            return ranks[other]
        return None

    expected = {(r, pid): [] for pid, r in enumerate(ranks)}
    north = 0
    links = {}
    for ticket, (name, dr, dc) in enumerate(DIRECTIONS, 1):
        for pid, r in enumerate(ranks):
            src = neighbor(pid, -dr, -dc)
            dst = neighbor(pid, dr, dc)
            value = src + 1 if src is not None else 0
            expected[r, pid].append((ticket, value))
            if name == "north":
                north += value
            links[ticket, pid] = dict(pid=pid, source=src, destination=dst,
                                      recvRank=peer(pid, src), sendRank=peer(pid, dst))
    expected[ranks[0], 0] += [(5, north), (9, north), (10, north)]
    out, _, capture = c.launch(image, n, **options)
    check(rows(out) == expected, (extent, periodic, rows(out), expected))

    for rank in range(n):
        local = [pid for pid, r in enumerate(ranks) if r == rank]
        text, _ = run([c.compiler, "--emit-protocol", image[0], n, rank], env=env)
        plan = json.loads(text)["projection"]
        check(plan["pids"] == local, text)
        exchanges = [op["exchange"] for op in plan["steps"] if "exchange" in op]
        wanted = [dict(ticket=i, dir=direction[0], input=0, links=[links[i, j] for j in local])
                  for i, direction in enumerate(DIRECTIONS, 1)]
        check(exchanges == wanted, (exchanges, wanted))

        ir, _ = run([c.compiler, "--emit-llvm", image[0], n, rank], env=env)
        tables = re.findall(r"^@routes(\d+) = .*?\] \[(.*)\]$", ir, re.MULTILINE)
        actual = [(int(i), list(map(int, re.findall(r"i64 (-?\d+)", data)))) for i, data in tables]
        descriptors = [(e["ticket"], [v if v is not None else -1
                                       for link in e["links"] for v in link.values()])
                       for e in wanted if e["links"]]
        check(actual == descriptors, (actual, descriptors))

        events = (capture / f"rank-{rank}.llvproto").read_text().splitlines()[3:-1]
        local_events = [s for s in events if s.startswith(("exchange ", "boundary ", "copy ", "no-send "))]
        oracle = []
        messages = 0
        for e in wanted:
            ticket = e["ticket"]
            step = code = ticket + 1
            header = f"{step} {ticket} 0 {code}"
            oracle.append(f"exchange {header} {len(local)}")
            for link in e["links"]:
                src, dst, pid = link["source"], link["destination"], link["pid"]
                if src is None:
                    oracle.append(f"boundary {header} {pid} 0")
                elif link["recvRank"] is None:
                    oracle.append(f"copy {header} {src} {pid} {src + 1}")
                else:
                    messages += 1
                if dst is None:
                    oracle.append(f"no-send {header} {pid}")
                elif link["sendRank"] is not None:
                    messages += 1
        check(local_events == oracle, (local_events, oracle))
        life = (capture / f"rank-{rank}.llvlife").read_text().splitlines()[3:-1]
        check(sum(s.startswith("request ") for s in life) == messages, life)
        check(f"join 27 10 1 1 {int(rank == ranks[0])} 1" in events, events)
    return capture


def damage(c, image, capture, periodic):
    path = capture / "rank-0.llvproto"
    lines = path.read_text().splitlines()
    first = next(i for i, line in enumerate(lines) if line.startswith("exchange 2 "))
    second = next(i for i, line in enumerate(lines) if line.startswith("exchange 3 "))
    third = next(i for i, line in enumerate(lines) if line.startswith("exchange 4 "))
    cases = [
        lines[:first] + lines[second:],
        lines[:first] + lines[second:third] + lines[first:second] + lines[third:],
        lines[:first] + lines[first:second] + lines[first:],
    ]
    # On a wrapped axis of length two, north and south have identical
    # endpoints and payloads. Corrupt just the direction, keeping all IDs.
    if periodic:
        i = next(i for i in range(first, second) if lines[i].startswith("irecv "))
        bad = lines[i].split()
        check(bad[4] == "2", bad)
        bad[4] = "3"
        cases.append(lines[:i] + [" ".join(bad)] + lines[i+1:])
    if not periodic:
        for kind in ("boundary ", "no-send "):
            i = next(i for i, line in enumerate(lines) if line.startswith(kind))
            cases.append(lines[:i] + lines[i+1:])
            if kind == "boundary ":
                cases.append(lines[:i] + [lines[i].rsplit(" ", 1)[0] + " 1"] + lines[i+1:])
    try:
        for changed in cases:
            path.write_text("\n".join(changed) + "\n")
            _, err = run([c.compiler, "--check-traces", image[0], 2, capture, "--lifetime"],
                         env=c.env, success=False)
            check("rank 0" in err and "event" in err, err)
        path.write_text("\n".join(lines).replace('"version":4}', '"version":3}') + "\n")
        _, err = run([c.compiler, "--check-protocol-trace", image[0], 2, capture], env=c.env,
                     success=False)
        check("different program image" in err, err)
    finally:
        path.write_text("\n".join(lines) + "\n")


def main(c):
    source = (ROOT / "examples/grid.llo").read_text()
    for (r, col), periodic, sizes in [
            ((2, 3), "", [1, 2, 3, 7]), ((2, 3), "rows", [2, 3]),
            ((2, 3), "both", [1, 4]), ((3, 2), "cols", [2]),
            ((1, 3), "", [2]), ((3, 1), "", [2]),
            ((1, 3), "rows", [2]), ((3, 1), "cols", [2]),
            ((2, 2), "both", [4]), ((1, 1), "", [2]), ((1, 1), "both", [2])]:
        suffix = f" periodic {periodic}" if periodic else ""
        text = source.replace("grid 2 3", f"grid {r} {col}{suffix}")
        image = c.build(f"grid-{r}-{col}-{periodic or 'open'}", text)
        for n in sizes:
            capture = check_grid(c, image, (r, col), periodic, n)
            if (r, col, n) == (2, 3, 2):
                damage(c, image, capture, periodic)
        if (r, col) == (2, 3) and not periodic:
            check_grid(c, image, (r, col), periodic, 3, [2, 2, 0, 0, 2, 0])
    # Individual directions elaborate to the same four operations in this order.
    expanded = "\n".join(f"  %{d[0]} = iexchange i64 %values to {d} via host"
                          for d, _, _ in DIRECTIONS)
    explicit = source.replace("  %n, %s, %w, %e = iexchange i64 %values to neighbors", expanded)
    check_grid(c, c.build("explicit", explicit), (2, 3), "", 3)
    print(f"Passed {c.count} Cartesian MPI launches and directional trace mutations")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="llvos-grid-") as tmp:
        main(Campaign(Path(tmp), *map(Path, sys.argv[1:])))
