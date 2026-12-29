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
        if steps and left != right:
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
                 wave.replace("write %y", "write %x"),
                 wave.replace(", f64 %prev) write", ") write")]:
        path.write_text(text)
        run([c.compiler, "--check", path], env=c.env, success=False)


def inspected(text, names, size):
    code = []
    for name in names:
        for i in range(size):
            key = f"probe{name}{i}"
            code.extend([f"  %{key} = borrow.window read %{name} from {i} count 1 on 0",
                         f"  %v{key} = window.load f64 %{key}",
                         f"  close %{key}", f"  print f64 %v{key}"])
    return text.replace("  release ", "\n".join(code + ["  release "]), 1)


def pair_sum(xs):
    while len(xs) > 1:
        xs = [xs[i] + xs[i+1] if i+1 < len(xs) else xs[i] for i in range(0, len(xs), 2)]
    return xs[0]


def bits(xs, ty="f64"):
    return ["f0x" + struct.pack(">d" if ty == "f64" else ">f", x).hex() for x in xs]


def bulk_inputs(c):
    ssh, wave, leap = [(ROOT / f"examples/{name}.llo").read_text() for name in ("ssh", "wave", "leapfrog")]
    irregular = {"LLVOS_PLACEMENT": ",".join(map(str, IRREGULAR))}
    for name, text, reads in [("ssh", ssh, 2), ("wave", wave, 3)]:
        for size, ty in [(23, "f64"), (7, "f64"), (1, "f32")]:
            source = inspected(text.replace("23 across", f"{size} across"), ["y"], size)
            image = c.build(f"{name}-{size}", source.replace("f64", ty))
            x = [0, *range(1, size+1), 0]
            if name == "ssh":
                a = [1.0 - (i % 2) * 0.5 for i in range(size)]
                ys = [a[i]*x[i] + (1.5-a[i])*x[i+2] for i in range(size)]
            else:
                ys = [0.25*(x[i]+x[i+2]) + 1.5*x[i+1] - 1.5 for i in range(size)]
            for n, opts in [(1, {}), (3, {}), (4, irregular)]:
                ranks = IRREGULAR if opts else [i % n for i in range(7)]
                out, log, capture = c.launch(image, n, **opts)
                verify(out, ranks, bits([pair_sum(ys), *ys], ty))
                traffic(log, ranks, size, 1)
                life = (capture / "rank-0.llvlife").read_text().splitlines()
                deps = [e.split()[4:] for e in life if e.startswith("task ")][-1]
                check(len(deps) == reads and sum(e.startswith("stencil-return ") for e in life) == reads,
                      (life, deps))
                if n == 4 and name == "wave" and size == 7:
                    file = capture / "rank-1.llvlife"
                    lines = file.read_text().splitlines()
                    i = next(i for i, e in enumerate(lines) if e.startswith("task ") and len(e.split()) == 7)
                    lines[i] = lines[i].rsplit(" ", 1)[0]
                    file.write_text("\n".join(lines) + "\n")
                    _, err = run([c.compiler, "--check-traces", image[0], n, capture, "--lifetime"],
                                 env=c.settings(**opts), success=False)
                    check("rank 1" in err, err)

    # Forward a three-read ticket through either predecessor of a join.
    stmt = "launch @step(f64 neighbors %x, f64 %x, f64 %w) write %y"
    joined = wave.replace(f"  %j = {stmt}", f"""  %one = icmp eq i64 %size, 1
  br i1 %one, label %a1, label %a2
a1:
  %j1 = {stmt}
  br label %merge
a2:
  %j2 = {stmt}
  br label %merge
merge:
  %j = phi ticket [ %j1, %a1 ], [ %j2, %a2 ]""")
    image = c.build("joined-inputs", joined)
    for n in (1, 3):
        out, _, _ = c.launch(image, n)
        verify(out, [i % n for i in range(7)], bits([511.5]))

    path = c.root / "invalid-bulk.llo"
    for bad in [ssh.replace("right %x", "right %a"), ssh.replace("write %y", "write %x"),
                wave.replace("f64 %w) write", "i64 %w) write"),
                wave.replace("%w = alloc f64 23", "%w = alloc f64 24"),
                joined.replace("  wait %j", "  release %w\n  wait %j"),
                leap.replace("write %w", "write %x"),
                leap.replace("  wait %a", "  %bad = borrow.window read %w on 0\n  close %bad\n  wait %a"),
                leap.replace("  wait %a", "  release %x\n  wait %a")]:
        path.write_text(bad)
        run([c.compiler, "--check", path], env=c.env, success=False)
    print("Separate neighbors, multi-input wave, read loans and ticket joins passed", flush=True)


def leapfrog(c):
    text = (ROOT / "examples/leapfrog.llo").read_text()
    check(text.count(" = alloc ") == 2 and "phi region" not in text, text)
    # Independent four-buffer spelling. Each loop iteration writes the
    # other two regions and swaps both pairs on the back edge.
    four = text.replace("%x = alloc", "%x0 = alloc").replace("%w = alloc", "%w0 = alloc")
    four = four.replace("  %s = launch", """  %x1 = alloc f64 23 across all
  %w1 = alloc f64 23 across all
  %s = launch""").replace("write %x\n  wait %s", "write %x0\n  wait %s")
    four = four.replace("  %i = phi", """  %x = phi region [ %x0, %entry ], [ %x2, %loop ]
  %x2 = phi region [ %x1, %entry ], [ %x, %loop ]
  %w = phi region [ %w0, %entry ], [ %w2, %loop ]
  %w2 = phi region [ %w1, %entry ], [ %w, %loop ]
  %i = phi""")
    four = four.replace("write %w\n", "write %w2\n").replace("neighbors %w,", "neighbors %w2,")
    four = four.replace("write %x\n", "write %x2\n").replace("read %x on", "read %x2 on")
    four = four.replace("read %w on", "read %w2 on").replace("  ret void", "  release %x2\n  release %w2\n  ret void")
    for size in (23, 7):
        x, w = [float(i+1) for i in range(size)], [0.0] * size
        for _ in range(8):
            for a, b, sign in [(x, w, 1), (w, x, -1)]:
                pad = [0, *a, 0]
                for i in range(size):
                    b[i] += sign * (pad[i]+pad[i+2]) * 0.125
        expected = bits([pair_sum(x), pair_sum(w), *x, *w])
        for key, source, names, reads in [("two", text, ["x", "w"], 1), ("four", four, ["x2", "w2"], 2)]:
            image = c.build(f"leap-{key}-{size}", inspected(source, names, size).replace("23 across", f"{size} across"))
            ir, _ = run([c.compiler, "--emit-llvm", image[0], 3, 0], env=c.env)
            if reads == 1:
                check("ptr noalias %out" in ir and "%old = load i64, ptr %dst" in ir and
                      "%base0 = load ptr" not in ir, ir)
            for n, ranks in [(1, [0]*7), (3, [i % 3 for i in range(7)]), (4, IRREGULAR)]:
                out, log, capture = c.launch(image, n, LLVOS_PLACEMENT=",".join(map(str, ranks)))
                verify(out, ranks, expected)
                traffic(log, ranks, size, 16)
                events = (capture / "rank-0.llvlife").read_text().splitlines()
                check(sum(e.startswith("stencil-read ") for e in events) == 16*reads, events)
    print("Two-region leapfrog matches all words of the four-region loop", flush=True)


def scalar_inputs(c):
    # One worker can have different input layouts at different calls.
    # Test both absolute-index conversions and the register at a nonzero
    # parameter position. A purely local update must send no halos.
    source = """system @s = ring 7
define f64 @seed(f64 %i) {
  %v = fadd f64 %i, 1.0
  ret f64 %v
}
define f64 @mix(f64 %x, f64 %p, i64 %a, f64 %b, f64 %i, i64 %j) {
  %r = uitofp i64 %a to f64
  %z = uitofp i64 %j to f64
  %s = fmul f64 %p, %r
  %t = fadd f64 %x, %s
  %u = fadd f64 %t, %b
  %v = fadd f64 %u, %i
  %w = fadd f64 %v, %z
  ret f64 %w
}
define llo @boot() {
  %x = alloc f64 23 across all
  %p = alloc f64 23 across all
  %y = alloc f64 23 across all
  %s = launch @seed(f64 %index) write %x
  %t = launch @seed(f64 1.0) write %p
  wait %s
  wait %t
  %a = add i64 %nodes, 1
  %j = launch @mix(f64 %x, f64 %p, i64 %a, f64 0.25, f64 %index, i64 %index) write %y
  wait %j
  %w = borrow.window read %y on 0
  %sum = window.sum f64 %w
  close %w
  print f64 %sum
  release %x
  release %p
  release %y
  ret void
}
"""
    options = {"LLVOS_PLACEMENT": ",".join(map(str, IRREGULAR))}
    expected = [i+1 + 2*8 + 0.25 + i+i for i in range(23)]
    for mode in ("local", "halo", "pooled"):
        text = source
        ys = expected
        if mode == "halo":
            text = text.replace("f64 %x, f64 %p, i64 %a, f64 0.25", "f64 right %x, f64 %p, i64 %a, f64 0.25")
            ys = [v+1 if i != 22 else v-23 for i, v in enumerate(expected)]
        if mode == "pooled":
            # An in-place update with a body longer than the inline limit.
            # Keep the uniform and index operands live on both edge paths.
            text = text.replace("f64 %x, f64 %p, i64 %a, f64 0.25", "f64 left %x, f64 %p, i64 %a, f64 0.25")
            text = text.replace("write %y", "write %p").replace("read %y on", "read %p on")
            text = text.replace("  ret f64 %w", "\n".join(
                ["  %p0 = fadd f64 %w, 1.0"] + [f"  %p{i+1} = fadd f64 %p{i}, 1.0" for i in range(32)] +
                ["  ret f64 %p32"]))
            ys = [v + 32 for v in expected]
        key = "p" if mode == "pooled" else "y"
        image = c.build("mixed-" + mode, inspected(text, [key], 23))
        out, log, trace = c.launch(image, 4, **options)
        verify(out, IRREGULAR, bits([pair_sum(ys), *ys]))
        traffic(log, IRREGULAR, 23, int(mode != "local"))
        for rank in range(4):
            lines = (trace / f"rank-{rank}.llvproto").read_text().splitlines()
            check([s.split()[-1] for s in lines if s.startswith("flow-argument ")] == ["8"], lines)
    # The same worker at two sites must not accidentally reuse a literal
    # or the first site's halo/element mapping.
    both = source.replace("  %w = borrow", """  %k = launch @mix(f64 left %x, f64 %y, i64 2, f64 1.5, f64 %index, i64 %index) write %y
  wait %k
  %w = borrow""")
    out, log, _ = c.launch(c.build("both-layouts", inspected(both, ["y"], 23)), 4, **options)
    ys = [i + 2*x + 1.5 + i+i for i, x in enumerate(expected)]
    verify(out, IRREGULAR, bits([pair_sum(ys), *ys]))
    traffic(log, IRREGULAR, 23, 1)
    path = c.root / "bad-scalar.llo"
    for old, new, reason in [
            ("add i64 %nodes", "add i64 %rank", "rank-dependent worker input"),
            ("add i64 %nodes", "add i32 3", "type or dominance"),
            ("i64 %a, f64 0.25", "i64 %a, f64 %size", "one uniform"),
            ("i64 %a, f64 0.25", "i64 %a, f64 %a", "conflicting types i64, f64")]:
        path.write_text(source.replace(old, new))
        _, error = run([c.compiler, "--check", path], env=c.env, success=False)
        check(reason in error, error)
        if reason == "type or dominance":
            line = next(i for i, s in enumerate(source.splitlines(), 1) if "launch @mix" in s)
            check(f"line {line}" in error and "worker input %a" in error, error)
    print("Uniform registers, literals, indices and purely local inputs passed", flush=True)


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
    bulk_inputs(c)
    leapfrog(c)
    scalar_inputs(c)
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
