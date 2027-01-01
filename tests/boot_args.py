"""Run one immutable boot template under different sizes and MPI layouts."""

import json
from math import isqrt
import os
from pathlib import Path
import sys
import tempfile

from native import ROOT, check, rows, run


PROFILE = ROOT / "examples/profile.llo"


def block_sums():
    """Independent integer oracle. All nonzero terms are normal and ≥ 1.
    Represent them in units of 2^-52, rounding after each operation."""
    def root(i):
        if not i:
            return 0
        exponent = (i.bit_length() - 1) // 2
        squared = i << (2 * (52 - exponent))
        m = isqrt(squared)
        # A midpoint square would have a fractional part of 1/4.
        return (m + (4 * squared > (2 * m + 1)**2)) << exponent

    def rounded(s):
        unit = 1 << max(0, s.bit_length() - 53)
        q, r = divmod(s, unit)
        return (q + (2*r > unit or (2*r == unit and q % 2))) * unit

    result = []
    for start in range(0, 65536, 256):
        layer = [root(i) for i in range(start, start + 256)]
        for _ in range(8):
            layer = [rounded(a + b) for a, b in zip(layer[::2], layer[1::2])]
        total, = layer
        exponent = total.bit_length() - 53
        bits = ((1023 + exponent) << 52) + (total >> exponent) - (1 << 52)
        result.append(f"f0x{bits:016x}")
    check([result[k] for k in (0, 1, 255)] ==
          ["f0x40a544ec3a9a7344", "f0x40b37d82b2245ead", "f0x40eff7f6a828beba"], result[:2])
    return result


def arg(size, name="N"):
    return f"--llvos-arg={name}={size}"


def traces(path, env):
    path.mkdir()
    return dict(env, **{f"LLVOS_{kind}_TRACE": str(path) for kind in ("PROTOCOL", "WINDOW", "LIFETIME")})


def images(tools, stock, env, root, bc):
    cli, opt = tools / "llvos", tools / "llvos-opt"
    text, stage, rebuilt = root / "profile.ll", root / "stock.bc", root / "roundtrip.bc"
    run([stock / "opt", "-O2", bc, "-o", stage], env=env)
    run([tools / "llvos-dis", stage, "-o", text], env=env)
    run([stock / "llvm-as", text, "-o", rebuilt], env=env)
    ir = text.read_text()
    check("LLVOS|IMAGE|1|1|0|" in ir and str(2**60-1) not in ir, ir[:300])
    for file in (PROFILE, bc, text, rebuilt):
        report, _ = run([cli, "--check", file, "--json"], env=env)
        check(json.loads(report)["unbound"] == [dict(type="i64", name="N")], report)
        run([cli, "--check", file, arg(2**60-1)], env=env)
        ref, _ = run([cli, "--run-ref", file, 3, arg(512)], env=env)
        check([v for _, v in rows(ref)[0, 0]] == ["f0x40a544ec3a9a7344", "f0x40b37d82b2245ead"], ref)
        for kind in ("windows", "protocol", "llvm"):
            emit = [cli, "--emit-" + kind, file, 3, 0]
            _, err = run(emit, env=env, success=False)
            check("missing @boot" in err, err)
            result, _ = run([*emit, arg(512)], env=env)
            if kind == "llvm":
                ll = root / "rank.ll"
                ll.write_text(result)
                run([stock / "llvm-as", ll, "--disable-output"], env=env)
            else:
                check(json.loads(result)["peakArenaBytes"] == 1368, result[:200])

    # Each edit retains valid LLVM, JSON syntax and the original byte
    # length. Readers have to validate the template itself.
    for old, new, why in [
            ("LLVOS|IMAGE|1|1|", "LLVOS|IMAGE|2|1|", "generation"),
            ('"version":1', '"version":2', "Image version"),
            ('"parameters":[{"name":"N"', '"parameters":[{"name":"1"', "invalid identifier"),
            ('"type":"i64"', '"type":"f64"', "i64 @boot parameter"),
            ('"minimum":256', '"minimum":-10', "invalid LLVOS"),
            ('"offset":{"reg":{"id":4', '"offset":{"reg":{"id":9', "offset"),
            ('"count":256', '"count":257', "lower bound does not cover")]:
        damaged = ir.replace(old.replace('"', r'\22'), new.replace('"', r'\22'), 1)
        check(damaged != ir, old)
        text.write_text(damaged)
        run([stock / "llvm-as", text, "-o", stage], env=env)
        for cmd in ([cli, "--check", stage], [opt, "-O2", stage, "--disable-output"]):
            _, err = run(cmd, env=env, success=False)
            check(why in err, (old, why, err))


def slices(tools, mpi, env, root):
    cli = tools / "llvos"
    source = root / "slices.llo"
    bc = root / "slices.bc"
    source.write_text("""llo 1
define kernel @fill.each(write i64 %dst, i64 %value) {
  %result = call i64 @fill(i64 %value)
  store i64 %result to %dst
  ret void
}

define kernel @identity.each(write i64 %dst) {
  %absolute = add i64 %dst.base, %index
  %result = call i64 @identity(i64 %absolute)
  store i64 %result to %dst
  ret void
}

define llo @boot(i64 %words) {
  %a = alloc i64 %words across all
  %value = add i64 %words, 1
  %l, %r = split %a at 3
  %t = launch @fill.each(%l, %value)
  %u = launch @identity.each(%r)
  wait %u
  wait %t
  %v = borrow.window read %r on 0 via messages
  %sum = reduce.add i64 %v
  close %v
  print i64 %sum
  %b = merge %l, %r
  %w = borrow.window read %b from 1 count 2 on 0
  %total = reduce.add i64 %w
  close %w
  print i64 %total
  release %b
  ret void
}
""")
    run([tools / "llvos-as", source, "-o", bc], env=env)
    for n in (4, 9, 258):
        flag = arg(n, "words")
        out, _ = run([mpi, "-n", 3, tools / "llvos-lli", flag, bc], env=env)
        ref, _ = run([cli, "--run-ref", source, 3, flag], env=env)
        check(rows(out) == rows(ref) and [v for _, v in rows(out)[0, 0]] ==
              [sum(range(3, n)), 2*(n+1)], (n, out))
    # Even an immediately merged split has a value-dependent obligation.
    source.write_text("""llo 1
define llo @boot(i64 %N) {
  %a = alloc i64 %N across all
  %l, %r = split %a at 4
  %b = merge %l, %r
  release %b
  ret void
}
""")
    run([tools / "llvos-as", source, "-o", bc], env=env)
    for path in (source, bc):
        run([cli, "--check", path, arg(5)], env=env)
        _, err = run([cli, "--run-ref", path, 1, arg(4)], env=env, success=False)
        check("line 4" in err and "at least 5" in err, err)


def other_uses(tools, mpi, env, root):
    """Concrete bindings preserve shard operations, stencil loans and region moves."""
    cli, lli = tools / "llvos", tools / "llvos-lli"
    source, bc = root / "other.llo", root / "other.bc"
    for example, element, width in [("shards", "i64", 4), ("leapfrog", "double", 23),
                                    ("region-converge", "double", 9)]:
        original = (ROOT / f"examples/{example}.llo").read_text()
        shape = original.replace("@boot()", "@boot(i64 %N)").replace(
            f"alloc {element} {width} across", f"alloc {element} %N across")
        source.write_text(shape)
        run([tools / "llvos-as", source, "-o", bc], env=env)
        for n in (width, width + 5):
            # Compare against a separately checked program with literal extents.
            source.write_text(original.replace(f"alloc {element} {width} across",
                                               f"alloc {element} {n} across"))
            ref, _ = run([cli, "--run-ref", source, 3], env=env)
            capture = root / f"{example}-{n}"
            out, _ = run([mpi, "-n", 3, lli, "--llvos-broadcast", arg(n), bc], env=traces(capture, env))
            check(rows(out) == rows(ref) and out, (example, n, out, ref))
            run([cli, "--check-traces", bc, 3, capture, "--lifetime", arg(n)], env=env)

    # No large allocation is necessary to observe the last admissible
    # integer. Keep a fixed shared allocation alongside the parameter.
    source.write_text("""llo 1
system @cells = ring 3
define kernel @fill.each(write i64 %dst, i64 %value) {
  %result = call i64 @fill(i64 %value)
  store i64 %result to %dst
  ret void
}

define llo @boot(i64 %N) {
  %a = alloc.shared i64 3 across all
  %value = add i64 %N, 0
  %t = launch @fill.each(%a, %value)
  wait %t
  %w = borrow.window read %a from 1 count 1 on 0 via shared
  %v = reduce.add i64 %w
  close %w
  print i64 %v
  release %a
  ret void
}
""")
    run([tools / "llvos-as", source, "-o", bc], env=env)
    placed = dict(env, LLVOS_PLACEMENT="2,0,1", LLVOS_HOST_LIMIT_BYTES="24")
    for n in (1, 2**60-1):
        capture = root / f"placed-{n}"
        out, _ = run([mpi, "-n", 3, lli, "--llvos-broadcast", arg(n), bc], env=traces(capture, placed))
        ref, _ = run([cli, "--run-ref", source, 3, arg(n)], env=placed)
        check(rows(out) == rows(ref) and [v for _, v in rows(out)[2, 0]] == [n], (n, out))
        replay = [cli, "--check-traces", bc, 3, capture, "--lifetime", arg(n)]
        run(replay, env=placed)
        _, err = run(replay, env=env, success=False)
        check("different program image" in err, err)

    # The numeric body does not use the parameter. Replay must still
    # check the declaration and the value against the recorded program.
    source.write_text(source.read_text().replace("add i64 %N, 0", "add i64 1, 0"))
    capture = root / "unused"
    run([mpi, "-n", 3, lli, arg(1), source], env=traces(capture, env))
    replay = [cli, "--check-traces", source, 3, capture, "--lifetime"]
    run([*replay, arg(1)], env=env)
    _, err = run([*replay, arg(2)], env=env, success=False)
    check("different program image" in err, err)
    source.write_text(source.read_text().replace("%N", "%M"))
    _, err = run([*replay, arg(1, "M")], env=env, success=False)
    check("different program image" in err, err)

    # A parameter-dependent branch has no known outcome before binding.
    # Neither zero nor the maximum can stand in for the actual deciding rank.
    source.write_text((ROOT / "examples/decision.llo").read_text()
                      .replace("@boot()", "@boot(i64 %N)")
                      .replace("icmp eq i64 %rank, 3", "icmp eq i64 %rank, %N"))
    run([tools / "llvos-as", source, "-o", bc], env=env)
    for file in (source, bc):
        run([cli, "--inspect", file], env=env)
        run([cli, "--check", file, arg(3)], env=env)
        _, err = run([cli, "--check", file, arg(1)], env=env, success=False)
        check("rank 3 has no path" in err, err)
    placed = dict(env, LLVOS_PLACEMENT="3,0,2,3,0")
    capture = root / "decision"
    out, _ = run([mpi, "-n", 4, lli, "--llvos-broadcast", arg(3), bc], env=traces(capture, placed))
    ref, _ = run([cli, "--run-ref", ROOT / "examples/decision.llo", 4], env=placed)
    check(rows(out) == rows(ref) and out, (out, ref))
    run([cli, "--check-traces", source, 4, capture, "--lifetime", arg(3)], env=placed)


def integration(tools, mpi, env, root, bc, fast, exe):
    cli, lli = tools / "llvos", tools / "llvos-lli"
    expected = block_sums()
    for ranks in (1, 3):
        for size in (256, 512, 65536):
            flag = arg(size)
            wanted = {(0, 0): [(3 + 2*i, x) for i, x in enumerate(expected[:size//256])]}
            ref, _ = run([cli, "--run-ref", bc, ranks, flag], env=env)
            check(rows(ref) == wanted, (ranks, size, ref[:300]))
            for name, command in [
                    ("default", [lli, "--llvos-broadcast", flag, bc]),
                    ("O2", [lli, "--llvos-per-rank", flag, fast]),
                    ("linked", [exe, flag])]:
                capture = root / f"trace-{ranks}-{size}-{name}"
                job = traces(capture, dict(env, LLVOS_TRACE="1"))
                out, log = run([mpi, "-n", ranks, *command], env=job, limit=60)
                check(rows(out) == wanted, (name, size, ranks, out[:300]))
                policy = "O2" if name == "O2" else "default"
                check(log.count("policy=" + policy) == ranks, log[:300])
                replay = [cli, "--check-traces", PROFILE, ranks, capture, "--lifetime"]
                run([*replay, flag], env=env, limit=60)
                image = json.loads((capture / "rank-0.llvproto").read_text().splitlines()[2])
                check(image["binding"]["values"] == [size], image)
                if size == 512 and ranks == 3:
                    _, err = run([*replay, arg(256)], env=env, success=False)
                    check("different program image" in err, err)
                    run([*replay, arg("00512")], env=env)
    # Source and automatic mode. After classification argv belongs to
    # the distributed launcher. LLVM programs still see their own argv.
    out, _ = run([mpi, "-n", 3, lli, PROFILE, arg(512)], env=env)
    check([v for _, v in rows(out)[0, 0]] == expected[:2], out)
    print("Matched every bit and replayed the 18 size, rank and execution combinations", flush=True)


def rejections(tools, mpi, env, root, bc, exe):
    cli, lli = tools / "llvos", tools / "llvos-lli"
    broadcast = [lli, "--llvos-broadcast"]
    destination = root / "bound"
    _, err = run([cli, bc, arg(256), "-o", destination], env=env, success=False)
    check("link the unbound program" in err and not destination.exists(), err)
    for flag in ("--version", "--help"):
        out, err = run([cli, flag, arg(256)], env=env, success=False)
        check(not out and "--llvos-arg requires a program" in err, err)
    fixed = ROOT / "examples/hello.llo"
    out, err = run([mpi, "-n", 3, *broadcast, arg(256), fixed], env=env, success=False, expected_exit=2)
    check(not out and "no @boot parameters" in err, err)
    for flags, reason in [
            ([], "missing @boot"), ([arg(512, "M")], "unknown @boot"),
            ([arg(256), arg(256)], "duplicate @boot"), ([arg(0)], "out of range"),
            ([arg(2**60)], "out of range"), ([arg("1_024")], "invalid value"),
            ([arg(255)], "at least 256")]:
        for command in ([cli, "--run-ref", bc, 3, *flags],
                        [mpi, "-n", 3, *broadcast, *flags, bc], [mpi, "-n", 3, exe, *flags]):
            out, err = run(command, env=env, success=False, expected_exit=1 if command[0] == cli else 2,
                           limit=20)
            check(not out and reason in err, (command, err))
    # A broadcast sends the template only. Receivers must still bind
    # locally, even when their file is absent and their LLVM path is bad.
    absent = root / "absent.bc"
    for command, file, other in [([lli], [bc], [bc]), (broadcast, [bc], [absent]),
                                 ([lli, "--llvos-per-rank"], [bc], [bc]), ([exe], [], [])]:
        first = [mpi, "-n", 1, *command, arg(256), *file, ":", "-n", 1, "env",
                 "LLVM_CONFIG=/missing", *command]
        for flags in ([], [arg(512)], [arg(512, "M")], [arg(256), arg(256)]):
            out, err = run([*first, *flags, *other], env=env, success=False, expected_exit=2, limit=20)
            check(not out and "inconsistent global program" in err and "--llvos-arg" in err, err)
        out, err = run([*first, arg(256), *other, "extra"], env=env, success=False, expected_exit=2, limit=20)
        check(not out and "inconsistent global program" in err and "invalid @boot argument" in err, err)
        out, _ = run([*first, arg("00256"), *other], env=env)
        check(rows(out) == {(0, 0): [(3, "f0x40a544ec3a9a7344")]}, out)

    line = next(i for i, s in enumerate(PROFILE.read_text().splitlines(), 1) if " from %" in s)
    reason = f"line {line}: read window iteration 2, offset 256 count 256 outside slice of length 257"
    _, err = run([cli, "--run-ref", bc, 3, arg(257)], env=env, success=False)
    check(reason in err, err)
    for i, command in enumerate(([*broadcast, arg(257), bc], [exe, arg(257)])):
        capture = root / f"partial-{i}"
        out, err = run([mpi, "-n", 3, *command], env=traces(capture, env), success=False,
                       expected_exit=2, limit=20)
        check(err.count(reason) == 1 and (not out or rows(out) == {(0, 0): [(3, "f0x40a544ec3a9a7344")]}), err)
        for rank in range(3):
            events = (capture / f"rank-{rank}.llvproto").read_text().splitlines()[3:]
            check([e for e in events if e.startswith("flow-window ")] == ["flow-window 3 2 1 0 0 256"], events)

    for key, limit, why in [("LLVOS_HOST_LIMIT_BYTES", "2048", "host led by rank 0 needs 4096"),
                            ("LLVOS_ARENA_LIMIT_BYTES", "1367", "rank 0 needs 1368")]:
        capture = root / key
        local = dict(env, **{key: limit})
        out, err = run([mpi, "-n", 3, exe, arg(512)], env=traces(capture, local),
                       success=False, expected_exit=2)
        check(not out and why in err, err)
        run([cli, "--check-lifetime-trace", bc, 3, capture, "--rejected", arg(512)], env=local)
        for rank in range(3):
            events = (capture / f"rank-{rank}.llvlife").read_text().splitlines()[3:]
            check(not any(e.startswith("workers ") for e in events), events)
    print("Rejected invalid arguments, mismatched ranks, out-of-range reads and insufficient budgets", flush=True)


def main(tools, stock, mpi):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    env["PATH"] = f"{mpi.parent}:/usr/bin:/bin"
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        bc, fast, exe = root / "profile.bc", root / "profile-opt.bc", root / "profile"
        run([tools / "llvos-as", PROFILE, "-o", bc], env=env)
        run([tools / "llvos-opt", "-O2", bc, "-o", fast], env=env)
        run([tools / "llvos", bc, "-o", exe], env=env)
        before = [path.stat().st_mtime_ns for path in (bc, fast, exe)]
        images(tools, stock, env, root, bc)
        slices(tools, mpi, env, root)
        other_uses(tools, mpi, env, root)
        integration(tools, mpi, env, root, bc, fast, exe)
        rejections(tools, mpi, env, root, bc, exe)
        check(before == [path.stat().st_mtime_ns for path in (bc, fast, exe)], "input file changed")


if __name__ == "__main__":
    main(*(Path(path).absolute() for path in sys.argv[1:]))
