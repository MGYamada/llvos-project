"""Measure long LLO 1 computations and wide groups of outstanding loans."""

import json
from pathlib import Path
from statistics import median
import sys
import tempfile
from time import perf_counter

from support import ROOT, check, run


CLI = ROOT / ".lake/build/bin/llvos"
HEADER = """llo 1
define kernel @count(&reduce(add) [i64] %x) {
  ret i64 1
}
define llo @run() system %size {
  %x = alloc i64 1
"""


def exercise(root, samples):
    path = root / "long.llo"

    def measure(label, command, expected):
        times = []
        for _ in range(samples):
            start = perf_counter()
            out, err = run([CLI, *command], limit=90)
            times.append(perf_counter() - start)
            check(not err and out == expected, (label, out, err))
        print(f"{label}, median {median(times):.3f} s", flush=True)

    path.write_text("""llo 1
define llo @run(i64 %n) system %size {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %loop ]
  %next = add i64 %i, 1
  %more = icmp ult i64 %next, %n
  br i1 %more, label %loop, label %exit
exit:
  ret i64 %next
}
""")
    for n in (8000, 24000):
        measure(f"{n} control iterations", ["--run-ref", path, 2, f"--llvos-arg=n={n}"], f"{n}\n")
    for n in (20000, 40000):
        ops = "".join(f"  %v{i+1} = add i64 %v{i}, 1\n" for i in range(n))
        path.write_text(HEADER + "  %t = launch @count(%x)\n  wait %t\n  %v0 = load i64 %x, 0\n" +
                        ops + f"  release %x\n  ret i64 %v{n}\n}}\n")
        measure(f"{n} scalar instructions", ["--run-ref", path, 2], f"{n+1}\n")
        path.write_text(path.read_text().replace("  release", "  wait %t\n  release"))
        out, err = run([CLI, "--check", path, "--json"], success=False, expected_exit=1, limit=90)
        item, = json.loads(out)["diagnostics"]
        check(not err and (item["code"], item["line"], item["names"]) ==
              ("already-waited", n + 10, ["%t"]), item)
    for n in (2000, 4000):
        launches = "".join(f"  %t{i} = launch @count(%x)\n" for i in range(n))
        waits = "".join(f"  wait %t{i}\n" for i in reversed(range(n)))
        path.write_text(HEADER + launches + waits + "  %r = load i64 %x, 0\n  release %x\n  ret i64 %r\n}\n")
        measure(f"{n} pending reduction tickets", ["--run-ref", path, 2], f"{n}\n")
        path.write_text(HEADER + launches + "  ret void\n}\n")
        out, err = run([CLI, "--check", path, "--json"], success=False, expected_exit=1, limit=90)
        item, = json.loads(out)["diagnostics"]
        check(not err and item["code"] == "unjoined-operation" and item["line"] == n + 7, item)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="llvos-scaling-") as tmp:
        exercise(Path(tmp), int(sys.argv[1]) if len(sys.argv) > 1 else 1)
