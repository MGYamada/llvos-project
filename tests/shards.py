"""Exercise rank-local specialization with more shards than native stack frames."""

from pathlib import Path
import sys
import tempfile

from launch import Campaign
from native import check, run


ALLOC = """llo 1
system @s = ring 100000
define llo @boot() {
  %a = alloc i64 100000 across all
"""
END = """  release %a
  ret void
}
"""
# The last shard belongs to rank 1. Reading the whole region on rank 0
# must see it. Force messages to avoid a pair of RMA fences per remote word.
WINDOW = """  %last = borrow.window write %a from 99999 count 1 on 1 via local
  window.put i64 7 to %last
  close %last
  %w = borrow.window read %a on 0 via messages
  %sum = reduce.add i64 %w
  close %w
  print i64 %sum
"""


def test_shards(c):
    for name, body, expected in [("alloc", "", ""), ("window", WINDOW, "rank=0 pid=0 site=3 result=7\n")]:
        _, exe = c.build(name, ALLOC + body + END)
        # Limit the ranks themselves, leaving the MPI launcher unaffected.
        for command in ([exe], ["sh", "-c", 'ulimit -s 1024 && exec "$1"', "rank", exe]):
            out, log = run([c.launcher, "-np", 2, *command], cwd=c.empty, env=c.settings(), limit=90)
            check(out == expected, (name, command, out, log))
    print("100000 shards passed on two ranks with default and 1 MiB stacks")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="llvos-shards-") as tmp:
        test_shards(Campaign(Path(tmp), *map(Path, sys.argv[1:])))
