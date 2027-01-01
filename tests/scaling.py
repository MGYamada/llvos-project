"""Measure long checks and control loops, verifying diagnostics and results."""

import json
from pathlib import Path
from statistics import median
import sys
import tempfile
from time import perf_counter

from native import ROOT, check, run


CLI = ROOT / ".lake/build/bin/llvos"


def program(kind, lines):
    yield "llo 1"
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
            yield f"%v{i} = reduce.add i64 %w{i}"
            yield f"close %w{i}"
            yield f"%t{i} = spawn @identity(i64 %v{i}) on 0"
            yield f"wait %t{i}"
        yield "release %data"
    yield "ret void"
    yield "}"


def outstanding(root, samples):
    for kind in ("read", "add", "unjoined"):
        path = root / f"{kind}.llo"
        for n in (2000, 4000):
            lines = ["llo 1", "system @s = ring 4", "define llo @boot() {"]
            if kind == "unjoined":
                for i in range(n):
                    lines.extend([f"%g{i} = spawn @fill(i64 1) on all", f"%v{i} = wait %g{i}",
                                  f"%t{i} = iexchange i64 %v{i} to next"])
            else:
                lines.append(f"%x = alloc i64 {n} across all")
                lines.extend(f"%w{i} = borrow.window {kind} %x from {i} count 1 on 0" for i in range(n))
                lines.extend(f"close %w{i}" for i in range(n))
                lines.append("release %x")
            path.write_text("\n".join(lines + ["ret void", "}"]))
            times = []
            for _ in range(samples):
                start = perf_counter()
                out, err = run([CLI, "--check", path, "--json"], success=kind != "unjoined",
                               expected_exit=int(kind == "unjoined"))
                times.append(perf_counter() - start)
                items = json.loads(out)["diagnostics"]
                check(not err and len(items) == (2 * n if kind == "unjoined" else 0), len(items))
                if items:
                    for i in range(n):
                        ticket, field = items[2*(n-i-1):2*(n-i)]
                        check((ticket["names"], ticket["line"], field["names"], field["line"]) ==
                              ([f"%t{i}"], 6+3*i, [f"%v{i}", f"%t{i}"], 5+3*i), (ticket, field))
            print(f"{kind} {n} outstanding, median {median(times):.3f} s", flush=True)


def control_loop(root, samples):
    source = """llo 1
define llo @boot() {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %j, %loop ]
  %t = spawn @identity(i64 %pid) on all
  %v = wait %t
  %field, %s = reduce.add i64 %v on all
  %j = add i64 %i, 1
  %c = icmp ult i64 %j, ITERATIONS
  br i1 %c, label %loop, label %done
done:
  %u = spawn @identity(i64 %i) on 0
  wait %u
  ret void
}
"""
    path = root / "loop.llo"
    for n in (8000, 24000):
        path.write_text(source.replace("ITERATIONS", str(n)))
        times = []
        for _ in range(samples):
            start = perf_counter()
            out, err = run([CLI, "--run-ref", path, 2])
            times.append(perf_counter() - start)
            check(not err and out == f"rank=0 pid=0 site={3*n} result={n-1}\n", (out, err))
        print(f"control {n} iterations, median {median(times):.3f} s", flush=True)


def labeled_block(root, samples):
    path = root / "block.llo"
    for n in (15000, 30000):
        body = "".join(f"%t{i} = spawn @identity(i64 {i}) on all\n%v{i} = wait %t{i}\nrelease %v{i}\n"
                       for i in range(n))
        for label in ("", "entry:\n"):
            path.write_text("llo 1\ndefine llo @boot() {\n" + label + body + "ret void\n}\n")
            times = []
            for _ in range(samples):
                start = perf_counter()
                out, err = run([CLI, "--check", path])
                times.append(perf_counter() - start)
                check(out == f"{path}: OK\n" and not err, (out, err))
            print(f"{label.strip() or 'implicit'} {3*n} instructions, median {median(times):.3f} s",
                  flush=True)


def exercise(root, samples):
    run([CLI, "--version"])
    control_loop(root, samples)
    labeled_block(root, samples)
    outstanding(root, samples)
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
