#!/usr/bin/env python3
"""Compare worker operations and a periodic Life glider against Python and Lean."""

import json
from pathlib import Path
import sys
import tempfile

from launch import Campaign
from native import check, rows, run


def workers(c):
    inputs = (0, 1, 2, 2**63 - 1, 2**63, 2**63 + 1, 2**64 - 1)
    operations = [
        ("lshr", 0, lambda x: x),
        ("lshr", 1, lambda x: x >> 1),
        ("lshr", 63, lambda x: x >> 63),
        ("eq", 2**63, lambda x: int(x == 2**63)),
        ("ult", 2**63, lambda x: int(x < 2**63)),
    ]
    code = ["llo 1", "system @test = ring 1"]
    boot = ["define llo @boot() {"]
    expected = []
    for op, rhs, evaluate in operations:
        expr = f"{op} i64 %x, {rhs}"
        if op in ("eq", "ult"):
            expr = f"icmp {expr}\n  %result = zext i1 %y to i64"
        result = "%y" if op == "lshr" else "%result"
        code.append(f"define i64 @{op}{rhs}(i64 %x) {{\n  %y = {expr}\n  ret i64 {result}\n}}")
        for x in inputs:
            site = len(expected)
            boot.append(f"  %g{site} = spawn @{op}{rhs}(i64 {x}) on all\n  wait %g{site}")
            expected.append((site, evaluate(x)))
    image = c.build("workers", "\n".join(code + boot + ["  ret void", "}"]))
    out, _, _ = c.launch(image, 2)
    check(rows(out) == {(0, 0): expected}, (out, expected))

    for count in ("64", "65", str(2**64 - 1), "%x"):
        path = c.root / "bad.llo"
        path.write_text(image[0].read_text().replace("lshr i64 %x, 0", f"lshr i64 %x, {count}"))
        out, err = run([c.compiler, "--check", path, "--json"], success=False, expected_exit=1)
        d, = json.loads(out)["diagnostics"]
        check(not err and (d["code"], d["line"]) == ("invalid-argument", 4), (count, d))


def life(steps):
    # A horizontal three-cell sum followed by vertical shifts reaches
    # the four diagonals as well. Pack the old cell into the low bit.
    source = ["""llo 1
system @life = grid 5 5 periodic both
define i64 @glider(i64 %pid) {
  %a.bit = icmp eq i64 %pid, 1
  %a = zext i1 %a.bit to i64
  %b.bit = icmp eq i64 %pid, 7
  %b = zext i1 %b.bit to i64
  %below.bit = icmp ult i64 %pid, 10
  %below = zext i1 %below.bit to i64
  %under.bit = icmp ult i64 %pid, 13
  %under = zext i1 %under.bit to i64
  %row = xor i64 %below, %under
  %tip = or i64 %a, %b
  %live = or i64 %tip, %row
  ret i64 %live
}
define i64 @evolve(i64 %key) {
  %neighbors = lshr i64 %key, 1
  %three.bit = icmp eq i64 %neighbors, 3
  %three = zext i1 %three.bit to i64
  %aliveWithTwo.bit = icmp eq i64 %key, 5
  %aliveWithTwo = zext i1 %aliveWithTwo.bit to i64
  %next = or i64 %three, %aliveWithTwo
  ret i64 %next
}
define llo @boot() {
  %g0 = spawn @glider(i64 %pid) on all
  %v0 = wait %g0
  print i64 %v0"""]
    for t in range(1, steps + 1):
        source.append(f"""  %w{t} = iexchange i64 %v{t-1} to west
  %e{t} = iexchange i64 %v{t-1} to east
  %left{t} = wait %w{t}
  %right{t} = wait %e{t}
  %sides{t} = field.add i64 %left{t}, %right{t}
  %row{t} = field.add i64 %sides{t}, %v{t-1}
  %n{t} = iexchange i64 %row{t} to north
  %s{t} = iexchange i64 %row{t} to south
  %above{t} = wait %n{t}
  %below{t} = wait %s{t}
  %outer{t} = field.add i64 %above{t}, %below{t}
  %count{t} = field.add i64 %outer{t}, %sides{t}
  %twice{t} = field.add i64 %count{t}, %count{t}
  %key{t} = field.add i64 %twice{t}, %v{t-1}
  %g{t} = spawn @evolve(i64 %key{t}) on all
  %v{t} = wait %g{t}
  print i64 %v{t}""")
    return "\n".join(source + ["  ret void", "}"])


def glider(c):
    steps = 20  # Four steps advance the glider by one row and one column.
    image = c.build("life", life(steps))
    out, _, _ = c.launch(image, 2)
    actual = rows(out)
    cells = [(r, col) for r in range(5) for col in range(5)]
    board = {(0, 1), (1, 2), (2, 0), (2, 1), (2, 2)}
    expected = {cell: [int(cell in board)] for cell in cells}
    for _ in range(steps):
        new = set()
        for r, col in cells:
            count = sum(((r + dr) % 5, (col + dc) % 5) in board
                        for dr in (-1, 0, 1) for dc in (-1, 0, 1) if dr or dc)
            if count == 3 or (count == 2 and (r, col) in board):
                new.add((r, col))
            expected[r, col].append(int((r, col) in new))
        board = new
    check(len(actual) == len(cells), actual)
    for pid, cell in enumerate(cells):
        values = [v for _, v in actual[pid % 2, pid]]
        check(values == expected[cell], (cell, values, expected[cell]))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        campaign = Campaign(Path(tmp), Path(sys.argv[1]), Path(sys.argv[2]))
        workers(campaign)
        glider(campaign)
    print("Checked logical shifts, unsigned comparisons and 20 generations of a Life glider")
