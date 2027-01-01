"""Data-dependent LLVM control, linear rights and independent MPI evidence."""

import json
import math
from pathlib import Path
import sys
import tempfile

from field_add import adjacency
from launch import Campaign
from native import ROOT, check, rows, run
from stencil import bits, checksum, pair_sum


def example(name):
    return (ROOT / "examples" / (name + ".llo")).read_text()


def bad(c, text, reason=""):
    path = c.root / "rejected.llo"
    path.write_text(text)
    report, _ = run([c.compiler, "--check", path, "--json"], env=c.env, success=False)
    ds = json.loads(report)["diagnostics"]
    check(ds and any(reason in d["message"] for d in ds), (ds, reason, text))
    return ds[0]


def inspect(c, image, n, assembler, **options):
    env = c.settings(**options)
    out, _ = run([c.compiler, "--emit-llvm", image[0], n, 0], env=env)
    module = c.root / "cfg.ll"
    module.write_text(out)
    run([assembler, module, "--disable-output"])
    for kind, key in (("protocol", "projection"), ("windows", "commands")):
        text, _ = run([c.compiler, "--emit-" + kind, image[0], n, 0], env=env)
        data = json.loads(text)
        check(key in data and len(data["control"]) == len(data["blocks"]) > 1, data)
        check("choices" in data and "peakArenaBytes" in data, data)
        check(len(data["successors"]) == len(data["blocks"]) and
              len(data["procedures"]) == len(data["regions"]), data)
    return out


def events(capture, rank, ext="llvproto"):
    return (capture / f"rank-{rank}.{ext}").read_text().splitlines()[3:-1]


def values(output):
    return [v for seq in rows(output).values() for _, v in seq]


def block_windows(c):
    source = example("window-blocks")
    loop = c.build("blocks", source)
    out, _, capture = c.launch(loop, 3)
    flat = source.split("  br label %read")[0] + "".join(
        f"""  %w{k} = borrow.window read %f from {k * 256} count 256 on 0
  %s{k} = reduce.fadd double %w{k}
  close %w{k}
  print double %s{k}
  release %s{k}
""" for k in range(256)) + source.split("done:\n")[1]
    path = c.root / "unrolled.llo"
    path.write_text(flat)
    baseline, _ = run([c.compiler, "--run-ref", path, 3], env=c.env)
    expected = bits([pair_sum([math.sqrt(i) for i in range(k, k+256)]) for k in range(0, 65536, 256)])
    # Independently rounded checkpoints from the LLVM compatibility design.
    check([expected[i] for i in (0, 1, 255)] ==
          ["f0x40a544ec3a9a7344", "f0x40b37d82b2245ead", "f0x40eff7f6a828beba"], expected[:2])
    check(values(out) == values(baseline) == expected, values(out)[:4])
    for rank in range(3):
        flow = [e.split()[3:] for e in events(capture, rank) if e.startswith("flow-window ")]
        check(flow == [[str(k+1), str(k*256), str(k*256), "256"] for k in range(256)], flow[:4])
    # Refuse both a lying offset register and a changed physical fragment.
    for ext, before, after in [("llvproto", "flow-window 3 2 1 0 0 256", "flow-window 3 2 1 1 0 256"),
                               ("llvtrace", "load 4 2 0 0 256", "load 4 2 0 1 256")]:
        path = capture / ("rank-0." + ext)
        raw = path.read_text()
        check(before in raw, before)
        path.write_text(raw.replace(before, after, 1))
        run([c.compiler, "--check-traces", loop[0], 3, capture, "--lifetime"], env=c.env, success=False)
        path.write_text(raw)

    # Split at a non-shard boundary. The actual interval [254,324)
    # crosses two owners. The first two words qualify for messages.
    view = """llo 1
system @s = ring 3
define kernel @identity.each(write i64 %dst) {
  %absolute = add i64 %dst.base, %index
  %result = call i64 @identity(i64 %absolute)
  store i64 %result to %dst
  ret void
}

define kernel @fill.each(write i64 %dst, i64 %value) {
  %result = call i64 @fill(i64 %value)
  store i64 %result to %dst
  ret void
}

define llo @boot() {
entry:
  %a = alloc i64 768 across all
  %t = launch @identity.each(%a)
  wait %t
  %lo, %hi = split %a at 10
  %off = add i64 240, 4
  %w = borrow.window read %hi from %off count 70 on 2
  %other = launch @fill.each(%lo, 3)
  %x.field, %x = reduce.add i64 %w on all
  close %w
  wait %other
  print i64 %x.field
  %b = merge %lo, %hi
  release %b
  ret void
}
"""
    image = c.build("across", view)
    for opts, routes in [({}, ["messages", "rma"]), ({"LLVOS_WINDOW_DISABLE": "messages"}, ["rma"])]:
        out, log, trace = c.launch(image, 4, LLVOS_PLACEMENT="3,0,1", **opts)
        check(values(out) == [sum(range(254, 324))]*3, out)
        check(all("route=" + r in log for r in routes), log)
        check(any(e.endswith(" 1 244 254 70") for e in events(trace, 2)), events(trace, 2))
    for route in ("shared", "messages", "rma"):
        forced = view.replace("on 2", "on 2 via " + route)
        if route == "shared":
            forced = forced.replace("alloc i64", "alloc.shared i64")
        out, log, _ = c.launch(c.build("force-" + route, forced), 3)
        check(values(out) == [sum(range(254, 324))]*3 and "route=" + route in log, log)

    one = view.replace("240, 4", "757, 0").replace("count 70", "count 1").replace(
        "%x.field, %x = reduce.add i64 %w on all", "%x.field = window.load i64 %w")
    out, _, _ = c.launch(c.build("last", one), 4)
    check(values(out) == [767], out)
    bad(c, view.replace("(%lo, 3)", "(%hi, 3)"), "conflicts")
    bad(c, view.replace("240, 4", "%rank, 4"), "rank-dependent window offset")
    bad(c, view.replace("%off count", "%missing count"), "uniform i64")
    line = next(i for i, s in enumerate(view.splitlines(), 1) if " from %" in s)
    wrong_type = bad(c, view.replace("add i64 240, 4", "add i32 240, 4"), "i64")
    check(wrong_type["line"] == line and wrong_type["names"] == ["%off"], wrong_type)
    duplicate = bad(c, view.replace("count 70", "count 70 from 1 count 80"), "on PID")
    check(duplicate["line"] == line, duplicate)
    bad(c, view.replace("count 70", "count 759"), "outside slice")
    bad(c, view.replace("count 70", "count %off"))
    bad(c, one.replace("count 1", "count 2"), "requires one word")

    # A job that made it past admission can fail on a later iteration.
    # Keep an RMA window and a ticket live when the coordinated stop fires.
    late = source.replace("65536", "511").replace("%next, 256", "%next, 2").replace(
        "  br label %read", """  %live = borrow.window read %f on 1 via rma
  %pending = spawn @identity(i64 1) on all
  br label %read""").replace("  release %f", "  close %live\n  wait %pending\n  release %f")
    for name, text, it, offset, count, length in [
            ("late", late, 2, 256, 256, 511),
            ("overflow", one.replace("757, 0", "0, -1"), 1, 2**64-1, 1, 758)]:
        path, exe = c.build(name, text)
        line = next(i for i, s in enumerate(text.splitlines(), 1) if " from %" in s)
        reason = (f"line {line}: read window iteration {it}, offset {offset} "
                  f"count {count} outside slice of length {length}")
        _, err = run([c.compiler, "--run-ref", path, 4], env=c.env, success=False)
        check(reason in err, err)
        _, err = run([c.launcher, "-np", 4, exe], env=c.settings(), success=False, expected_exit=2)
        check(err.count(reason) == 1, err)
        c.count += 1
    print("Looped reads, slice-relative bounds, collective stop and range replay passed", flush=True)


def entry_blocks(c):
    negative_zero = """llo 1
define llo @boot() {
entry:
  %flag = icmp eq i8 -0, 0
  br i1 %flag, label %yes, label %no
yes:
  %a = spawn @identity(i64 1) on all
  %x = wait %a
  print i64 %x
  ret void
no:
  ret void
}
"""
    out, _, _ = c.launch(c.build("negative-zero", negative_zero), 2)
    check(values(out) == [1, 1], out)
    bad(c, negative_zero.replace("-0", "-129"), "exceeds")

    fixture = ROOT / "tests/fixtures/abi8-control"
    source = (fixture.parent / "replica.llo").read_text()
    image = c.build("replica", source)
    out, _, fresh = c.launch(image, 1)
    check(values(out) == [4, 4], out)
    embedded = (fresh / "rank-0.llvproto").read_text().splitlines()[2]
    check("program" in json.loads(embedded), embedded)
    for command in ("protocol", "window", "lifetime"):
        run([c.compiler, f"--check-{command}-trace", image[0], 1, fixture], env=c.env, success=False)
    run([c.compiler, "--check-traces", image[0], 1, fresh, "--lifetime"], env=c.env)
    other = c.root / "changed.llo"
    other.write_text(source.replace("i64 2", "i64 3"))
    _, error = run([c.compiler, "--check-traces", other, 1, fresh], env=c.env, success=False)
    check("different program image" in error, error)

    implicit = """llo 1
define kernel @fill.each(write i64 %dst, i64 %value) {
  %result = call i64 @fill(i64 %value)
  store i64 %result to %dst
  ret void
}

define llo @boot() {
  %buf = alloc i64 4 across all
  %job = launch @fill.each(%buf, %size)
  wait %job
  %w = borrow.window read %buf on 0
  %sum = reduce.add i64 %w
  close %w
  print i64 %sum
  release %buf
  ret void
}
"""
    image = c.build("implicit", implicit)
    out, _, capture = c.launch(image, 3)
    check(values(out) == [12], out)
    explicit = c.root / "explicit.llo"
    explicit.write_text(implicit.replace("@boot() {\n", "@boot() {\nentry:\n"))
    run([c.compiler, "--check-traces", explicit, 3, capture, "--lifetime"], env=c.env)
    for text in (implicit, explicit.read_text()):
        bad(c, text.replace("%size", "%rank"), "rank-dependent worker input")
    print("Single-block launch, old graph rejection and straight-line replay passed", flush=True)


def loans(c, assembler):
    source = example("control")
    image = c.build("choice", source)
    separate = source.replace("  br label %join\nfive:", "  wait %x\n  br label %join\nfive:")
    separate = separate.replace("  br label %join\njoin:", "  wait %y\n  br label %join\njoin:")
    phi = "  %job = phi ticket [ %x, %two ], [ %y, %five ]\n"
    separate = separate.replace(phi + "  wait %job\n", "")
    split = c.build("wait-on-each-side", separate)
    for n, expected in ((1, 16), (4, 40)):
        for exe in (image, split):
            out, _, capture = c.launch(exe, n)
            check(values(out) == [expected], out)
            for r in range(n):
                life = events(capture, r, "llvlife")
                check(sum(e.startswith("task ") for e in life) == 1, life)
    # Reject duplication, a shifted range, a changed owner and missing obligations.
    bad(c, source.replace(phi, phi + phi.replace("%job", "%other")), "duplicate linear")
    bad(c, source.replace("wait %job", "wait %job\n  wait %job"), "already waited")
    bad(c, source.replace("wait %job", "wait %x"))
    bad(c, separate.replace("  wait %y\n", ""))
    bad(c, source.replace("%a = alloc", "%b = alloc i64 8 across all\n  %a = alloc")
        .replace("(%a, 5)", "(%b, 5)"), "invariant")
    sliced = source.replace("  %g =", "  %l, %r = split %a at 4\n  %g =")
    bad(c, sliced.replace("(%a, 2)", "(%l, 2)").replace("(%a, 5)", "(%r, 5)"),
        "invariant")
    bad(c, source.replace("[ %y, %five ]", "[ %x, %two ]"), "predecessor")
    bad(c, source.replace("label %five", "label %nowhere"))
    diag = bad(c, source.replace("br i1 %small", "br i1 %total"))
    check("br i1" in source.splitlines()[diag["line"]-1], diag)
    bad(c, source.replace("  wait %job", "  %copy = select i1 %small, i64 %job, i64 %job\n  wait %job"))
    bad(c, source.replace("entry:", "rank:"), "reserved block")
    # An input read and output write travel together, even through split waits.
    jacobi = example("jacobi").replace("  wait %j", """  %small = icmp ult i64 %size, 2
  br i1 %small, label %left, label %right
left:
  wait %j
  br label %done
right:
  wait %j
  br label %done
done:""")
    j = c.build("jacobi", jacobi)
    for n in (1, 3):
        check(values(c.launch(j, n)[0]) == [checksum(16)], n)
    bad(c, jacobi.replace("left:\n  wait %j", "left:"))
    # A loop maintains one outstanding operation at every header.
    loop = example("control-loop")
    image = c.build("loop", loop)
    ir = inspect(c, image, 4, assembler)
    check("phi i64" in ir and "br i1" in ir, ir)
    for n in (1, 2, 4):
        out, _, capture = c.launch(image, n)
        check(values(out) == [16 if n == 1 else 40], out)
        for r in range(n):
            life = events(capture, r, "llvlife")
            for kind in ("task", "task-wait", "task-done"):
                ids = [int(e.split()[2]) for e in life if e.startswith(kind + " ")]
                check(ids == list(range(1, n + 1)), (kind, life))
    bad(c, loop.replace("  %next =", "  %leak = alloc i64 8 across all\n  %next ="), "invariant")
    bad(c, loop.replace("  %first =", "  %lo, %hi = split %buf at 4\n  %first =")
        .replace("(%buf, 2)", "(%lo, 2)").replace("(%buf, 5)", "(%hi, 5)"))
    # Keep the loop-carried resource and SSA value live across the usual 512-op boundary.
    extra = "\n".join(f"  %t{i} = spawn @identity(i64 {i}) on all\n  %v{i} = wait %t{i}\n  release %v{i}"
                      for i in range(172))
    long = c.build("long", loop.replace("  %next =", extra + "\n  %next ="))
    ir = inspect(c, long, 2, assembler)
    check(ir.count("define internal void @part") >= 2 and "phi i64" in ir, ir[-500:])
    out, _, capture = c.launch(long, 2)
    check(values(out) == [40] and sum(e.startswith("join ") for e in events(capture, 1)) == 172, out)
    print("Linear branching, stencil returns and loop generations passed", flush=True)


def switches(c, assembler):
    source = """llo 1
define llo @boot() {
  switch i64 %size, label %other [
    i64 1, label %small
    i64 2, label %small
  ]
small:
  %v = phi i64 [ 9, %0 ],
               [ 9, %0 ]
  %ok = icmp eq i64 %v, 9
  br i1 %ok,
    label %good,
    label %other
good:
  %x = spawn @identity(i64 %v) on 0
  br label %done
other:
  %y = spawn @identity(i64 4) on 0
  br label %done
done:
  %ticket = phi llo.ticket [ %x, %good ],
                           [ %y, %other ]
  wait %ticket
  ret void
}
"""
    image = c.build("switch", source)
    ir = inspect(c, image, 2, assembler)
    check("switch i64" in ir and "phi i64" in ir, ir)
    for n in (1, 2, 3):
        check(values(c.launch(image, n)[0]) == [9 if n < 3 else 4], n)
    bad(c, source.replace("[ 9, %0 ]", "[ 4, %0 ]", 1), "phi inputs")
    bad(c, source.replace("i64 2, label %small", "i64 1, label %small"), "switch cases")
    bad(c, source.replace("[ 9, %0 ],\n", ""), "phi inputs")
    print("Repeated switch destinations and multiline phi operands passed", flush=True)


def fields(c):
    for periodic, total in ((False, 96), (True, 256)):
        source = example("field-loop")
        if periodic:
            source = source.replace("grid 3 3", "grid 3 3 periodic both")
        image = c.build("periodic" if periodic else "open", source)
        expected = adjacency(periodic)[0]
        for n in (1, 3, 6):
            ranks = [pid % n for pid in range(9)]
            if n == 6:
                ranks = [5, 1, 5, 0, 5, 1, 0, 1, 1]
            out, _, capture = c.launch(image, n, LLVOS_PLACEMENT=",".join(map(str, ranks)))
            wanted = {(r, pid): [(28, expected[-1][pid])] for pid, r in enumerate(ranks)}
            wanted[ranks[0], 0].append((29, total))
            check(rows(out) == wanted, (out, wanted))
            for r in range(n):
                actual = [tuple(map(int, e.split()[2:])) for e in events(capture, r)
                          if e.startswith("published ")]
                history = [(step, pid, row[pid]) for step, row in enumerate(expected)
                           for pid, rank in enumerate(ranks) if r == rank]
                check(actual == history, (r, actual, history))
    print("Open and periodic four-step field loops passed on 1, 3 and 6 ranks", flush=True)


def feedback(c, assembler):
    source = example("feedback")
    image = c.build("feedback", source)
    inspect(c, image, 3, assembler)
    for n, history in ((1, [1, 2, 3, 106]), (2, [2, 3, 106]), (3, [3, 106]),
                       (4, [4, 5, 10]), (5, [5, 10])):
        out, _, capture = c.launch(image, n)
        check(values(out) == [2 * history[-1]], out)
        for rank in range(n):
            trace = events(capture, rank)
            args = [int(e.split()[-1]) for e in trace if e.startswith("flow-argument ")]
            check(args == history, (n, rank, history, args))
            check(sum(e.startswith("reduce ") for e in trace) == len(history) - 1, trace)
    bad(c, source.replace("[ %size, %entry ]", "[ %rank, %entry ]"), "rank-dependent worker input")
    bad(c, source.replace("launch @fill.each(%buffer, %final)", "launch @fill.each(%buffer, %below)"), "dominance")
    print("Replicated runtime feedback into spawn and launch with early exits passed", flush=True)


def moving_rights(c):
    program = """llo 1
system @ring = ring 3
define llo @boot() {
entry:
  %alone = icmp eq i64 %size, 1
  br i1 %alone, label %left, label %right
left:
  %a = spawn @identity(i64 2) on all
  %u = wait %a
  %x = iexchange i64 %u to next
  br label %join
right:
  %b = spawn @identity(i64 5) on all
  %v = wait %b
  %y = iexchange i64 %v to next
  br label %join
join:
  %request = phi ticket [ %x, %left ], [ %y, %right ]
  %input = phi field [ %u, %left ], [ %v, %right ]
  %out = wait %request
  release %input
  print i64 %out
  ret void
}
"""
    image = c.build("reader", program)
    for n, value in ((1, 2), (4, 5)):
        check(values(c.launch(image, n)[0]) == [value] * 3, n)
    bad(c, program.replace("  %out = wait %request\n  release %input",
                           "  release %input\n  %out = wait %request"))
    # Both incoming tickets include an implicit read at the preceding site.
    launch = "launch @jacobi.each(%x, %y)"
    jacobi = example("jacobi").replace(f"  %j = {launch}", f"""  %one = icmp eq i64 %size, 1
  br i1 %one, label %left, label %right
left:
  %jl = {launch}
  br label %merge
right:
  %jr = {launch}
  br label %merge
merge:
  %j = phi ticket [ %jl, %left ], [ %jr, %right ]""")
    image = c.build("paired", jacobi)
    for n in (1, 3):
        check(values(c.launch(image, n)[0]) == [checksum(16)], n)
    # Keep a closed contributor's loan alive across the back edge, then
    # select the final read handle using a linear phi at a second join.
    windows = """llo 1
define llo @boot() {
entry:
  %a = alloc i64 4 across all
  %w = borrow.window add %a on 0
  %t = borrow.window add %a on 0
  window.add i64 10 to %w
  close %w
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %loop ]
  window.add i64 1 to %t
  %next = add i64 %i, 1
  %again = icmp ult i64 %next, %size
  br i1 %again, label %loop, label %finish
finish:
  close %t
  %one = icmp eq i64 %size, 1
  br i1 %one, label %left, label %right
left:
  %l = borrow.window read %a on 0
  br label %done
right:
  %r = borrow.window read %a on 0
  br label %done
done:
  %read = phi window [ %l, %left ], [ %r, %right ]
  %sum = reduce.add i64 %read
  print i64 %sum
  close %read
  release %a
  ret void
}
"""
    image = c.build("epoch", windows)
    for n in (1, 3):
        check(values(c.launch(image, n)[0]) == [4 * (10 + n)], n)
    bad(c, windows.replace("  close %t", "  release %a\n  close %t"))
    bad(c, windows.replace("%r = borrow.window read", "%r = borrow.window write"), "invariant")
    bad(c, windows.replace("  window.add i64 1 to %t", "  close %t"))
    print("Exchange readers, stencil-pair phis, returned loans and window phis passed", flush=True)


def region_swap(c):
    source = """llo 1
define kernel @identity.each(read i64 %src, write i64 %dst) {
  %left = load.offset i64 %src, -1
  %right = load.offset i64 %src, 1
  %sum = add i64 %left, %right
  %result = call i64 @identity(i64 %sum)
  store i64 %result to %dst
  ret void
}

define llo @boot() {
entry:
  %a = alloc i64 8 across all
  %b = alloc i64 8 across all
  br label %l
l:
  %x = phi region [ %a, %entry ], [ %y, %l ]
  %y = phi region [ %b, %entry ], [ %x, %l ]
  %i = phi i64 [ 0, %entry ], [ %i1, %l ]
  %j = launch @identity.each(%x, %y)
  wait %j
  %i1 = add i64 %i, 1
  %c = icmp ult i64 %i1, 4
  br i1 %c, label %l, label %d
d:
  release %x
  release %y
  ret void
}
"""
    seeded = source.replace("define llo", """define kernel @seed(write i64 %dst) {
  store i64 %index to %dst
  ret void
}
define llo""").replace("  br label %l", "  %seed = launch @seed(%a)\n"
                           "  wait %seed\n  br label %l").replace("  release %x", """  %w = borrow.window read %y on 0
  %s = reduce.add i64 %w
  close %w
  print i64 %s
  release %x""")
    for steps in (3, 4):
        image = c.build(f"swap-{steps}", seeded.replace("%i1, 4", f"%i1, {steps}"))
        xs = list(range(8))
        for _ in range(steps):
            padded = [0, *xs, 0]
            xs = [padded[i] + padded[i+2] for i in range(8)]
        for ranks in (1, 3):
            out, _, _ = c.launch(image, ranks)
            check(values(out) == [sum(xs)], out)
    bad(c, source.replace("[ %x, %l ]", "[ %y, %l ]"), "duplicate linear phi input")
    no_task = source.replace("  %j = launch @identity.each(%x, %y)\n  wait %j\n", "")
    for allocation in ["alloc i64 9", "alloc.shared i64 8", "alloc double 8"]:
        bad(c, no_task.replace("%b = alloc i64 8", "%b = " + allocation), "invariant")
    borrow = no_task.replace("  br label %l", "  %w = borrow.window read %a on 0\n  br label %l")
    bad(c, borrow.replace("  release %x", "  close %w\n  release %x"), "loan")


def launch_locations(c):
    source = """llo 1
define llo @boot() {
entry:
  %t = spawn @identity(i64 7) on 0
  %v = wait %t
  %other = icmp eq i64 %rank, 1
  br i1 %other, label %peek, label %join
peek:
  %x = extract i64 %v on 0
  br label %join
join:
  ret void
}
"""
    image = c.build("read", source)
    path, _ = image
    run([c.compiler, "--check", path], env=c.env)
    run([c.compiler, "--run-ref", path, 1], env=c.env)
    for option in ("--run-ref", "--emit-protocol", "--emit-windows", "--emit-llvm"):
        args = [] if option == "--run-ref" else [0]
        _, err = run([c.compiler, option, path, 2, *args], env=c.env, success=False)
        check(f"{path}: line 9:" in err and "%peek" in err and "%v" in err
              and "rank 1 cannot read PID 0 in block 1" in err, err)
    _, log, _ = c.launch(image, 2, reject="cannot read PID 0")
    check("llvos --run-ref FILE.llo 2" in log and "original .llo" in log and "LLVOS_PLACEMENT" in log, log)
    _, _, capture = c.launch(image, 2, LLVOS_PLACEMENT="1,0")
    # Renaming the source and shifting every line preserves the numeric image.
    renamed = c.root / "renamed.llo"
    renamed.write_text("\n\n" + source.replace("peek", "read").replace("%v", "%field"))
    run([c.compiler, "--check-traces", renamed, 2, capture, "--lifetime"],
        env=c.settings(LLVOS_PLACEMENT="1,0"))
    # The first extract is legal. Point to the second, before the terminator.
    renamed.write_text(source.replace("on 0\n  %v", "on all\n  %v")
                       .replace("  %x =", "  %first = extract i64 %v on 1\n  %x ="))
    _, err = run([c.compiler, "--run-ref", renamed, 2], env=c.env, success=False)
    check("line 10:" in err and "cannot read PID 0" in err, err)
    choice = ROOT / "examples/decision.llo"
    _, err = run([c.compiler, "--run-ref", choice, 2], env=c.env, success=False)
    check(f"{choice}: line 5:" in err and "%choice" in err and "outside MPI world" in err, err)


def admission(c):
    source = """llo 1
define llo @boot() {
entry:
  %one = icmp eq i64 %size, 1
  br i1 %one, label %left, label %right
left:
  %l = alloc i64 8 across all
  release %l
  br label %exit
right:
  %r = alloc i64 8 across all
  release %r
  br label %exit
exit:
  ret void
}
"""
    image = c.build("exclusive", source)
    for n in (1, 2):
        _, _, capture = c.launch(image, n, LLVOS_HOST_LIMIT_BYTES="64", LLVOS_ARENA_LIMIT_BYTES="64")
        life = events(capture, 0, "llvlife")
        check(sum(s.startswith("arena ") for s in life) == 1, life)
    c.launch(image, 2, LLVOS_HOST_LIMIT_BYTES="63", reject="needs 64 arena bytes")
    # Domain discovery is a property of the prospective graph. The
    # selected path may skip every shared allocation and still has to
    # replay that same domain map, including a preparation veto.
    shared = c.build("shared", source.replace("%l = alloc ", "%l = alloc.shared "))
    for n in (1, 2):
        _, _, capture = c.launch(shared, n)
        for mode in ("--check-protocol-trace", "--check-window-trace", "--check-lifetime-trace"):
            run([c.compiler, mode, shared[0], n, capture], env=c.settings())
    c.launch(shared, 2, LLVOS_ARENA_LIMIT_BYTES="1", reject="needs 32 arena bytes")
    # On the small path every rank needs a private allocation. On the
    # other path the entire host needs one distributed allocation. The
    # two branches are exclusive, even when they join at the same block.
    mixed = source.replace("%l = alloc i64 8 across all", "%l = alloc.local i64 4")
    alt = c.build("private-or-distributed", mixed)
    c.launch(alt, 1, LLVOS_HOST_LIMIT_BYTES="64")
    c.launch(alt, 2, LLVOS_HOST_LIMIT_BYTES="64", LLVOS_ARENA_LIMIT_BYTES="32")
    c.launch(alt, 2, LLVOS_HOST_LIMIT_BYTES="63", reject="needs 64 arena bytes")
    pre = """  %rank0 = icmp eq i64 %rank, 0
  br i1 %rank0, label %private, label %join
private:
  %mem = alloc.local i64 8
  release %mem
  br label %join
join:
"""
    begin, end = "llo 1\ndefine llo @boot() {\nentry:\n", "  ret void\n}\n"
    dist = "  %all = alloc i64 8 across all\n  release %all\n"
    # Rank 1 can already own its 32 bytes when rank 0 still holds 64.
    before = c.build("before", begin + pre + dist + end)
    c.launch(before, 2, LLVOS_HOST_LIMIT_BYTES="64", reject="needs 96 arena bytes")
    c.launch(before, 2, LLVOS_HOST_LIMIT_BYTES="96", LLVOS_ARENA_LIMIT_BYTES="64")
    # In the opposite order the distributed free includes a host barrier.
    after = c.build("after", begin + dist + pre + end)
    c.launch(after, 2, LLVOS_HOST_LIMIT_BYTES="64", LLVOS_ARENA_LIMIT_BYTES="64")
    # At 2 ranks the oversized branch is unchosen but must still be checked.
    more = source.replace("  release %l", "  %m = alloc i64 8 across all\n  release %m\n  release %l")
    c.launch(c.build("overlap", more), 2, LLVOS_HOST_LIMIT_BYTES="64", reject="needs 128 arena bytes")
    c.launch(image, 1, LLVOS_ARENA_LIMIT_BYTES="63", reject="needs 64 arena bytes")
    loop = example("control-loop").replace("  %next =", "  %tmp = alloc i64 8 across all\n"
                                           "  release %tmp\n  %next =")
    carried = c.build("carried", loop)
    c.launch(carried, 2, LLVOS_HOST_LIMIT_BYTES="64", reject="needs 128 arena bytes")
    c.launch(carried, 2, LLVOS_HOST_LIMIT_BYTES="128")
    bad(c, source.replace("%size", "%rank"), "rank-dependent")
    private = example("private")
    scratch = c.build("scratch", private)
    c.launch(scratch, 1, LLVOS_HOST_LIMIT_BYTES="64")
    c.launch(scratch, 4, LLVOS_HOST_LIMIT_BYTES="64", reject="needs 128 arena bytes")
    out, _, capture = c.launch(scratch, 4, LLVOS_HOST_LIMIT_BYTES="128", LLVOS_ARENA_LIMIT_BYTES="64")
    check(rows(out) == {(0, 0): [(0, 0)], (1, 1): [(0, 1)]}, out)
    for r in range(4):
        for ext in ("llvlife", "llvproto"):
            commands = [int(e.split()[3]) for e in events(capture, r, ext)
                        if e.startswith("flow-local ")]
            check(commands == ([8, 9, 10, 11] if r < 2 else []), commands)
    life = capture / "rank-0.llvlife"
    original = life.read_text().splitlines()
    local = [e for e in original if e.startswith("flow-local ")]
    others = [e for e in original if not e.startswith("flow-local ")]
    for key, diagnostic in (("workers ", "outside"), ("group ", "out of order")):
        index = next(i for i, line in enumerate(others) if line.startswith(key))
        life.write_text("\n".join(others[:index] + local + others[index:]) + "\n")
        _, err = run([c.compiler, "--check-traces", scratch[0], 4, capture, "--lifetime"],
                     env=c.settings(LLVOS_HOST_LIMIT_BYTES="128"), success=False)
        check("rank 0" in err and diagnostic in err, err)
    life.write_text("\n".join(e for e in original
                             if not (e.startswith("flow-local ") and e.split()[3] == "11")) + "\n")
    _, err = run([c.compiler, "--check-traces", scratch[0], 4, capture, "--lifetime"],
                 env=c.settings(LLVOS_HOST_LIMIT_BYTES="128"), success=False)
    check("rank 0" in err and "flow-local" in err, err)
    bad(c, private.replace("to %a, 7", "to %a, 8"), "out-of-bounds")
    bad(c, private.replace("  release %b", "  release %b\n  release %b"), "unavailable")
    bad(c, private.replace("  release %a", ""))
    bad(c, private.replace("%x = local.load", "release %a\n  %x = local.load"), "private access")
    print("Exclusive branches and loop-carried peak reservations passed", flush=True)


def tamper(c, image, capture, env):
    def reject(rank, edit):
        path = capture / f"rank-{rank}.llvproto"
        original = path.read_text()
        lines = original.splitlines()
        edit(lines)
        try:
            path.write_text("\n".join(lines) + "\n")
            _, err = run([c.compiler, "--check-traces", image[0], 4, capture, "--lifetime"],
                         env=env, success=False)
            check(f"rank {rank}" in err, err)
        finally:
            path.write_text(original)

    def first(lines, name):
        return next(i for i, e in enumerate(lines) if e.startswith(name + " "))

    def swap(lines, a, b):
        lines[a], lines[b] = lines[b], lines[a]

    def stale(lines):
        a, b, _ = [i for i, e in enumerate(lines) if e.startswith("flow-receive ")]
        x, y = lines[a].split(), lines[b].split()
        check(x[-1] == y[-1], (x, y))
        x[3], y[3] = y[3], x[3]  # Retain timestamps, participants and values.
        lines[a], lines[b] = " ".join(x), " ".join(y)

    reject(1, stale)
    reject(1, lambda ls: ls.pop(first(ls, "flow-receive")))
    reject(1, lambda ls: ls.insert(first(ls, "flow-receive"), ls[first(ls, "flow-receive")]))
    reject(1, lambda ls: swap(ls, first(ls, "flow-receive"), first(ls, "flow-sync")))
    reject(3, lambda ls: ls.pop(first(ls, "flow-confirm")))
    reject(3, lambda ls: swap(ls, first(ls, "flow-sync"), first(ls, "flow-confirm")))
    reject(0, lambda ls: ls.__setitem__(first(ls, "flow-edge"), "flow-edge 2 0 6"))
    reject(0, lambda ls: swap(ls, first(ls, "flow-edge"), first(ls, "reduce")))


def decisions(c, assembler):
    source = example("decision")
    image = c.build("decision", source)
    placement = dict(LLVOS_PLACEMENT="3,0,2,3,0")
    inspect(c, image, 4, assembler, **placement)
    for seed, expected, rounds in ((1, 20, 3), (2, 20, 2), (5, 25, 1)):
        exe = image if seed == 1 else c.build(f"seed{seed}", source.replace("i64 1)", f"i64 {seed})"))
        out, _, capture = c.launch(exe, 4, **placement)
        check(values(out) == [expected] and (3, 0) in rows(out), out)
        for rank in range(4):
            protocol = events(capture, rank)
            group = [e.split() for e in protocol if e.startswith("flow-sync ")]
            check([int(v[3]) for v in group] == list(range(rounds)), group)
            check([int(v[4]) for v in group] == [1] * (rounds - 1) + [0], group)
            mark = "flow-decide " if rank == 3 else "flow-receive "
            check(sum(e.startswith(mark) for e in protocol) == rounds, protocol)
            if rank == 1:
                check(not any(e.startswith("published ") for e in protocol), protocol)
        if seed == 1:
            tamper(c, image, capture, c.settings(**placement))
    c.launch(image, 4, reject="cannot read PID")
    # Projection accounts for PID-less ranks and each receiver exactly once.
    c.launch(c.build("omit", source.replace("to all", "to [0, 2]")), 4, reject="rank 1", **placement)
    bad(c, source.replace("to all", "to [0, 1, 2, 2]"), "distinct")
    bad(c, source.replace("to all", "to [0, 1, 2, 3]"), "distinct")
    diag = bad(c, source.replace("%rank, 3", "%rank, 2"), "rank 3")
    check("br i1 %owner" in source.splitlines()[diag["line"]-1] and "%loop" in diag["message"], diag)
    bad(c, source.replace("  %got =", "  %early = icmp eq i1 %got, 0\n  %got ="))
    bad(c, source.replace("  %got =", "  %twiceGot = receive i1 %choice\n  %got ="), "duplicate")
    bad(c, source.replace("  %got =", "  %leak = reduce.add i64 %values\n  %got ="))
    # A receipt never completes an unrelated task.
    bad(c, source.replace("define llo", """define kernel @seed(write i64 %dst) {
  store i64 1 to %dst
  ret void
}
define llo""").replace("  %job =", "  %buf = alloc i64 8 across all\n"
        "  %t = launch @seed(%buf)\n  %job ="))
    print("Runtime reductions, PID-less rank, receive/sync ordering and tamper detection passed", flush=True)


def overlapping(c):
    text = example("choices")
    image = c.build("choices", text)
    out, _, capture = c.launch(image, 4)
    check(rows(out) == {(r, r): [(0, r)] for r in (1, 2)}, out)
    for r, ids in enumerate([[0, 1], [1], [0, 1], [0]]):
        source, _ = run([c.compiler, "--emit-protocol", image[0], 4, r], env=c.env)
        rank = json.loads(source)
        turns = rank["procedures"][0]["turns"]
        check([t["choice"] for t in turns] == ids, rank)
        for t in turns:
            d = t["choice"]
            check(t == dict(choice=d, owner=[3, 0][d], receivers=[[0, 2], [1, 2]][d],
                            role="decide" if [3, 0][d] == r else "receive"), t)
        check(len(rank["successors"][0]) == 1, rank)
        trace = [int(e.split()[2]) for e in events(capture, r) if e.startswith("flow-sync ")]
        check(trace == ids, (r, trace))
    # Rank 2 waits for the second result before taking the first. That
    # would withhold rank 0's first acknowledgement indefinitely.
    first, second = "%a = receive i1 %first", "%b = receive i1 %second"
    bad(c, text.replace(first + "\n  " + second, second + "\n  " + first), "out-of-order")
    bad(c, text.replace("%c = receive", "%d = receive i1 %second\n  %c = receive"), "duplicate")
    bad(c, text.replace("  %a = receive", "  %extra = reduce.add i64 %ranks\n  %a = receive"),
        "rank-dependent")
    print("Overlapping participant sets, forwarding and cyclic wait rejection passed", flush=True)


def subgroup(c, config, probe):
    text = example("subgroup")
    link = c.root / "control.link"
    flags = config.read_text().splitlines()
    flags.insert(1, str(probe))
    link.write_text("\n".join(flags) + "\n")
    c.env["LLVOS_LINK_CONFIG"] = str(link)
    image = c.build("subgroup", text)
    c.env["LLVOS_LINK_CONFIG"] = str(config.absolute())
    out, log, capture = c.launch(image, 4)
    check("independent ranks finished before receipt" in log, log)
    check(rows(out) == {(i, i): [(0, i)] for i in range(3)}, out)
    for r in range(4):
        trace = events(capture, r)
        sync = [e for e in trace if e.startswith("flow-sync ")]
        check(len(sync) == int(r in (0, 3)), trace)
        if r in (1, 2):
            check(not any(e.startswith(("flow-receive ", "flow-confirm ", "flow-decide "))
                          for e in trace), trace)
    print("PMPI confirmed unrelated ranks finish while the receiver is held back", flush=True)


def main(launcher, config, assembler, probe):
    with tempfile.TemporaryDirectory(prefix="llvos control ") as d:
        c = Campaign(Path(d), launcher, config)
        entry_blocks(c)
        block_windows(c)
        launch_locations(c)
        region_swap(c)
        loans(c, assembler)
        switches(c, assembler)
        fields(c)
        feedback(c, assembler)
        moving_rights(c)
        admission(c)
        decisions(c, assembler)
        overlapping(c)
        subgroup(c, config, probe)
        print(f"Checked {c.count} MPI launches with control flow")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
