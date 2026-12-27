"""Measure --check on long generated programs and verify their diagnostics."""

import json
from pathlib import Path
from statistics import median
import sys
import tempfile
from time import perf_counter

from native import ROOT, check, run


CLI = ROOT / ".lake/build/bin/llvos"


def program(kind, lines):
    yield "system @s = ring 4"
    yield "define llo @boot() {"
    if kind == "exchange":
        yield "%start = spawn @identity(i64 %pid) on all"
        yield "%v = wait %start"
        for i in range(lines // 2):
            yield f"%t{i} = iexchange i64 %v to next"
            yield f"%result{i} = wait %t{i}"
    else:
        yield "%data = alloc i64 8 across all"
        for i in range(lines // 5):
            yield f"%w{i} = borrow.window read %data on 0"
            yield f"%v{i} = window.sum i64 %w{i}"
            yield f"close %w{i}"
            yield f"%t{i} = spawn @identity(i64 %v{i}) on 0"
            yield f"wait %t{i}"
        yield "release %data"
    yield "ret void"
    yield "}"


def exercise(root, samples):
    run([CLI, "--version"])
    for kind in ("exchange", "window"):
        path = root / f"{kind}.llo"
        for lines in (20_000, 40_000):
            source = list(program(kind, lines))
            path.write_text("\n".join(source))
            times = []
            for _ in range(samples):
                start = perf_counter()
                out, err = run([CLI, "--check", path])
                times.append(perf_counter() - start)
                check(out == f"{path}: OK\n" and not err, (out, err))
            print(f"{kind} {lines} repeated instructions, median {median(times):.3f} s", flush=True)

        # A ticket consumed near the start must still be distinguished from
        # an unknown ticket, even after 40,000 intervening instructions.
        source.insert(-2, "wait %t0")
        path.write_text("\n".join(source))
        out, err = run([CLI, "--check", path, "--json"], success=False, expected_exit=1)
        item, = json.loads(out)["diagnostics"]
        check(not err and (item["code"], item["line"], item["names"]) ==
              ("already-waited", len(source) - 2, ["%t0"]), item)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="llvos-scaling-") as tmp:
        exercise(Path(tmp), int(sys.argv[1]) if len(sys.argv) > 1 else 1)
