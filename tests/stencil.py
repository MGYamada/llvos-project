#!/usr/bin/env python3
"""Check bulk Jacobi values, loans and traffic independently of placement."""

from collections import Counter
from pathlib import Path
import re
import struct
import sys
import tempfile

from launch import Campaign
from native import ROOT, check, rows, run


SOURCE = (ROOT / "examples/jacobi.llo").read_text()
MOD = 2**64
INVERSE = pow(5, -1, MOD)
IRREGULAR = [3, 3, 0, 2, 2, 0, 3]  # Idle rank 1, local edges and repeated peers.


def program(size):
    return SOURCE.replace("alloc i64 16", f"alloc i64 {size}")


def checksum(size):
    # Each input participates twice except for the two endpoints.
    squares = size * (size + 1) * (2 * size + 1) // 6
    return (2 * (2 * squares - 1 - size**2) + size) * INVERSE % MOD


def probe(size):
    # Only the test instrumentation scales with length. Look at every
    # output so a permutation of equal-rank halo messages is observable.
    queries = []
    for i in range(size):
        queries.extend([f"  %r{i} = borrow.window read %y from {i} count 1 on 0 via messages",
                        f"  %v{i} = window.sum i64 %r{i}", f"  close %r{i}", f"  print i64 %v{i}"])
    return program(size).replace("  release %y", "\n".join(queries + ["  release %y"]))


def values(size):
    padded = [0] + [i**2 for i in range(1, size + 1)] + [0]
    result = [(2 * (padded[i] + padded[i+2]) + 1) * INVERSE % MOD for i in range(size)]
    check(sum(result) % MOD == checksum(size), result)
    return [checksum(size)] + result


def traffic(log, ranks, size, steps):
    # Each cross-rank boundary exchanges one word each way. Shards after
    # the last nonempty PID have no boundaries.
    q, r = divmod(size, len(ranks))
    expected = Counter()
    for i in range(1, min(size, len(ranks))):
        left, right = ranks[i-1:i+1]
        if left != right:
            offset = i * q + min(i, r)
            expected[left, offset, right, right] += steps
            expected[right, offset, left, left] += steps
    pattern = r"LLVOS rank=(\d+) stencil=\d+ boundary=(\d+) send=(\d+) recv=(\d+)"
    actual = Counter(tuple(map(int, entry)) for entry in re.findall(pattern, log))
    check(actual == expected, (actual, expected, log))


def verify(out, ranks, expected):
    streams = rows(out)
    key = (ranks[0], 0)
    check(streams.keys() == {key} and [v for _, v in streams[key]] == expected, (out, expected))


def check_loans(c):
    path = c.root / "bad.llo"
    for action in ["%wbad = borrow.window read %y on 0\n  close %wbad",
                   "%clear = launch @fill(i64 0) write %x\n  wait %clear",
                   "%overwrite = borrow.window write %x on 0\n  close %overwrite"]:
        path.write_text(SOURCE.replace("  wait %j", f"  {action}\n  wait %j"))
        _, err = run([c.compiler, "--check", path], env=c.env, success=False)
        check("wait %j" in err, err)
        path.write_text(SOURCE.replace("  wait %j", f"  wait %j\n  {action}"))
        run([c.compiler, "--check", path], env=c.env)
    # Both loans belong to one visible ticket, including shutdown diagnostics.
    path.write_text(SOURCE.split("  wait %j")[0] + "  ret void\n}\n")
    _, err = run([c.compiler, "--check", path], env=c.env, success=False)
    check(err.count("wait %j") == 1 and "input %j" not in err, err)
    path.write_text(SOURCE.replace("  wait %j", "  wait %j\n  wait %j"))
    _, err = run([c.compiler, "--check", path], env=c.env, success=False)
    check("already waited on %j" in err, err)
    # A partial view may have the same length as the output, but a
    # different owner partition. Reassembling the complete region is valid.
    sliced = SOURCE.replace("%x = alloc i64 16", "%x = alloc i64 32").replace(
        "  %j =", "  %left, %right = split %x at 16\n  %j =").replace(
        "neighbors %x", "neighbors %left").replace(
        "  release %x", "  %whole = merge %left, %right\n  release %whole")
    merged = SOURCE.replace("  %j =", "  %l, %r = split %x at 8\n  %full = merge %l, %r\n  %j =")
    path.write_text(merged.replace("neighbors %x", "neighbors %full").replace("release %x", "release %full"))
    run([c.compiler, "--check", path], env=c.env)
    for text in [SOURCE.replace("%y = alloc i64 16", "%y = alloc i64 15"),
                 SOURCE.replace("neighbors %x", "neighbors %y"), program(1), sliced]:
        path.write_text(text)
        run([c.compiler, "--check", path], env=c.env, success=False)


def two_inputs(c):
    heat = (ROOT / "examples/heat.llo").read_text()
    wave = heat.replace("  %s = fmul f64 %neighbors, 0.25\n  %c = fmul f64 %center, 0.5\n"
                        "  %value = fadd f64 %s, %c", "  %value = fsub f64 %neighbors, %center")
    wave = wave.replace("  %job =", """  %prev = alloc f64 19 across all
  %old = launch @seed(f64 1.0) write %prev
  wait %old
  %job =""").replace("neighbors %x, f64 %x", "neighbors %x, f64 %prev")
    wave = wave.replace("  release %x", "  release %prev\n  release %x")
    for name, source, size, ty in [("heat", heat, 19, "f64"), ("tiny", heat, 1, "f32"),
                                   ("wave", wave, 23, "f64"), ("short", wave, 4, "f32")]:
        loads = []
        for i in range(size):
            loads.extend([f"%r{i} = borrow.window read %y from {i} count 1 on 0",
                          f"%v{i} = window.load f64 %r{i}", f"close %r{i}", f"print f64 %v{i}"])
        text = source.replace("  release %x", "\n".join(loads + ["  release %x"]))
        image = c.build(name, text.replace("f64", ty).replace("19 across", f"{size} across"))
        xs = [0] + list(range(1, size + 1)) + [0]
        values = [((xs[i] + xs[i+2]) * 0.25 + xs[i+1] * 0.5 if source == heat
                   else xs[i] + xs[i+2] - 2) for i in range(size)]
        fmt = ">d" if ty == "f64" else ">f"
        expected = ["f0x" + struct.pack(fmt, v).hex() for v in [sum(values), *values]]
        for n, options in [(1, {}), (3, {}), (4, {"LLVOS_PLACEMENT": ",".join(map(str, IRREGULAR))})]:
            out, log, capture = c.launch(image, n, **options)
            ranks = IRREGULAR if options else [i % n for i in range(7)]
            verify(out, ranks, expected)
            traffic(log, ranks, size, 1)
            life = (capture / "rank-0.llvlife").read_text().splitlines()
            check(sum(s.startswith("stencil-return ") for s in life) == 2, life)

    # Each incoming ticket must carry both implicit read loans through the join.
    launch = "launch @step(f64 neighbors %x, f64 %prev) write %y"
    carried = wave.replace(f"  %job = {launch}", f"""  %one = icmp eq i64 %size, 1
  br i1 %one, label %left, label %right
left:
  %jl = {launch}
  br label %join
right:
  %jr = {launch}
  br label %join
join:
  %job = phi ticket [ %jl, %left ], [ %jr, %right ]""")
    image = c.build("carried-pair", carried)
    for n in (1, 3):
        out, _, _ = c.launch(image, n)
        verify(out, [i % n for i in range(7)], ["f0x" + struct.pack(">d", 322).hex()])

    path = c.root / "bad-pair.llo"
    for src in ("%x", "%prev"):
        path.write_text(carried.replace("  wait %job", f"  release {src}\n  wait %job"))
        run([c.compiler, "--check", path], env=c.env, success=False)
    for text in [wave.replace("  wait %job", "  release %prev\n  wait %job"),
                 wave.replace("  wait %job", "  %k = launch @seed(f64 0.0) write %prev\n  wait %job")]:
        path.write_text(text)
        _, err = run([c.compiler, "--check", path], env=c.env, success=False)
        check("wait %job" in err, err)
    for text in [wave.replace("alloc f64 19", "alloc f64 18", 1),
                 wave.replace("f64 %prev) write", "f32 %prev) write"),
                 wave.replace("write %y", "write %prev"),
                 wave.replace(", f64 %prev) write", ") write")]:
        path.write_text(text)
        run([c.compiler, "--check", path], env=c.env, success=False)


def range_workers(c):
    # The two instcombine passes may need more than one iteration.
    program = """define i64 @mod8(i64 %x) {
  %r = and i64 %x, 7
  ret i64 %r
}
define llo @boot() {
  %a = alloc i64 16 across all
  %j = launch @mod8(i64 %index) write %a
  wait %j
  %w = borrow.window read %a on 0
  %s = window.sum i64 %w
  close %w
  print i64 %s
  release %a
  ret void
}
"""
    for name, body, result in [
        ("mask", "and i64 %x, 7", 56),
        ("negate", "sub i64 0, %x", MOD - 120),
        ("nonzero", "eq i64 %x, 0\n  %r = eq i64 %h, 0", 15),
    ]:
        text = program.replace("and i64 %x, 7", body)
        if name == "nonzero":
            text = text.replace("%r = eq i64 %x", "%h = eq i64 %x")
        out, _, _ = c.launch(c.build(name, text), 2)
        check(rows(out) == {(0, 0): [(3, result)]}, out)


def main(c):
    range_workers(c)
    two_inputs(c)
    check_loans(c)
    for size, runs in [(16, [(1, None), (3, None), (4, IRREGULAR), (4, [2, 0, 2, 0, 2, 0, 2])]),
                       (3, [(4, IRREGULAR)]), (2, [(3, None)])]:
        image = c.build(f"inspect-{size}", probe(size))
        for n, placement in runs:
            ranks = placement or [i % n for i in range(7)]
            options = {"LLVOS_PLACEMENT": ",".join(map(str, ranks))} if placement else {}
            out, log, _ = c.launch(image, n, **options)
            verify(out, ranks, values(size))
            traffic(log, ranks, size, 1)

    # Two jobs may share the same input. The second wait must release only
    # its own read loan. After both waits the input is safe to release.
    twin = SOURCE.replace("  wait %j", """  %z = alloc i64 16 across all
  %k = launch @jacobi(i64 neighbors %x) write %z
  %input = borrow.window read %x on 0 via messages
  %before = window.sum i64 %input
  close %input
  print i64 %before
  wait %k
  wait %j
  %read = borrow.window read %z on 0 via messages
  %other = window.sum i64 %read
  close %read
  print i64 %other
  release %z""")
    bad = c.root / "early.llo"
    bad.write_text(twin.replace("  release %x\n", "").replace("  wait %j", "  release %x\n  wait %j"))
    _, err = run([c.compiler, "--check", bad], env=c.env, success=False)
    check("wait %j" in err, err)
    options = {"LLVOS_PLACEMENT": ",".join(map(str, IRREGULAR))}
    image = c.build("twin", twin.replace("alloc i64", "alloc.shared i64"))
    out, log, capture = c.launch(image, 4, **options)
    verify(out, IRREGULAR, [sum(i**2 for i in range(1, 17)), checksum(16), checksum(16)])
    traffic(log, IRREGULAR, 16, 2)
    # Even an idle rank must retain and return every logical read loan.
    file = capture / "rank-1.llvlife"
    events = file.read_text().splitlines()
    returns = [e for e in events if e.startswith("stencil-return ")]
    check(len(returns) == 2, events)
    events.remove(returns[0])
    file.write_text("\n".join(events) + "\n")
    _, err = run([c.compiler, "--check-traces", image[0], 4, capture, "--lifetime"],
                 env=c.settings(**options), success=False)
    check("rank 1" in err, err)

    # Run the uninstrumented example at both scales. Keep the million-word
    # checksum out of per-word trace capture and replay.
    for size in (16, 1_000_000):
        path, exe = c.build(f"jacobi-{size}", program(size))
        env = c.settings(**options, LLVOS_TRACE="1")
        ref, _ = run([c.compiler, "--run-ref", path, 4], env=env)
        out, log = run([c.launcher, "-np", 4, exe], cwd=c.empty, env=env)
        check(rows(ref) == rows(out), (ref, out))
        verify(out, IRREGULAR, [checksum(size)])
        traffic(log, IRREGULAR, size, 1)
    print("Passed bulk Jacobi values, halo counts, loan lifetimes and million-word scaling")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="llvos-stencil-") as tmp:
        main(Campaign(Path(tmp), *map(Path, sys.argv[1:])))
