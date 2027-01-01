#!/usr/bin/env python3
"""Check owner-local shard operations against the interpreter and independent oracles."""

from pathlib import Path
import sys
import tempfile

from launch import Campaign
from native import ROOT, check, rows, run


def stencil(c):
    source = (ROOT / "examples/shards.llo").read_text()
    for nodes, length, ranks, placement in [
        (4, 4, 3, [2, 2, 0, 2]),
        (64, 64, 3, None),
        (4, 11, 5, None),
        (4, 2, 2, [1, 1, 0, 0]),
    ]:
        text = source.replace("ring 4", f"ring {nodes}").replace("alloc i64 4", f"alloc i64 {length}")
        image = c.build(f"shift-{nodes}-{length}", text)
        options = {"LLVOS_PLACEMENT": ",".join(map(str, placement))} if placement else {}
        out, _, capture = c.launch(image, ranks, **options)
        sizes = [length // nodes + (pid < length % nodes) for pid in range(nodes)]
        x = [pid * sizes[pid] for pid in range(nodes)]
        expected = {}
        for pid in range(nodes):
            rank = placement[pid] if placement else pid % ranks
            stream = [(2, x[pid])]
            if pid == 0:
                stream.append((4, sum(x)))
            stream.append((5, x[pid-1] * sizes[pid]))
            expected[rank, pid] = stream
        check(rows(out) == expected, (out, expected))

        if nodes == 4 and length == 4:
            # Mutate a local store which is later overwritten. Replay must
            # observe every shard operation even if its final result is intact.
            path = capture / "rank-2.llvtrace"
            records = path.read_text().splitlines()
            index = next(i for i, r in enumerate(records) if r.startswith("shard-write ")) + 1
            check(records[index].startswith("data "), records[index])
            records[index] = records[index].rsplit(" ", 1)[0] + " 42"
            path.write_text("\n".join(records) + "\n")
            run([c.compiler, "--check-window-trace", image[0], ranks, capture],
                env=c.settings(**options), success=False, expected_exit=1)


def clipped(c):
    # The first original shard straddles the split. A live writer on the
    # prefix is legal. An overlapping reader is compatible with shard.sum.
    image = c.build("clipped", """llo 1
system @cells = ring 4
define kernel @fill.each(write i64 %dst, i64 %value) {
  %result = call i64 @fill(i64 %value)
  store i64 %result to %dst
  ret void
}

define llo @boot() {
  %a = alloc.shared i64 10 across all
  %l, %r = split %a at 2
  %task = launch @fill.each(%l, 7)
  %g = spawn @identity(i64 18446744073709551615) on all
  %v = wait %g
  shard.fill i64 %v to %r
  %read = borrow.window read %r on 0
  %x = shard.sum i64 %r
  close %read
  wait %task
  %whole = merge %l, %r
  %y = shard.sum i64 %whole
  %a1 = borrow.window add %whole on all
  window.add i64 %x to %a1
  close %a1
  %z = shard.sum i64 %whole
  print i64 %x
  print i64 %y
  print i64 %z
  release %whole
  ret void
}
""")
    out, _, _ = c.launch(image, 3)
    expected = {}
    for pid, size in enumerate([3, 3, 2, 2]):
        x = -1 if pid == 0 else -size
        y = x + 14 if pid == 0 else x
        z = y - 8 * size
        expected[pid % 3, pid] = [(site, value % 2**64) for site, value in [(4, x), (5, y), (7, z)]]
    check(rows(out) == expected, (out, expected))


def invalid(c):
    start = """llo 1
system @cells = ring 4
define kernel @init(write i64 %dst) {
  store i64 1 to %dst
  ret void
}
define llo @boot() {
  %a = alloc i64 8 across all
  %g = spawn @identity(i64 %pid) on all
  %v = wait %g
"""
    src = c.root / "invalid.llo"
    for body, reason in [
        ("release %v\nshard.fill i64 %v to %a", "released field"),
        ("%t = reduce.add i64 %v\nshard.fill i64 %t to %a", "one value per logical node"),
        ("release %a\n%x = shard.sum i64 %a", "was released"),
        ("%j = launch @init(%a)\n%x = shard.sum i64 %a", "conflicts with %j"),
        ("%w = borrow.window read %a on 1\nshard.fill i64 %v to %a", "conflicts with %w"),
        ("%w = borrow.window add %a on all\n%x = shard.sum i64 %a", "conflicts with %w"),
    ]:
        src.write_text(start + body + "\nret void\n}\n")
        _, err = run([c.compiler, "--check", src], env=c.env, success=False, expected_exit=1)
        check(reason in err, (reason, err))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        campaign = Campaign(Path(directory), Path(sys.argv[1]), Path(sys.argv[2]))
        invalid(campaign)
        stencil(campaign)
        clipped(campaign)
        print(f"Shard operations passed across {campaign.count} MPI launches")
