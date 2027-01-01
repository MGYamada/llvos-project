"""MPI admission, optimization, direct lli execution and deployed binaries."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from native import ROOT, check, rows, run


def automatic_startup(mpi, lli, alias, env, root, source, bc):
    # The rank with a missing file runs stock lli. Only the peer that found
    # a distributed program can bound its wait for MPI startup.
    missing = root / "no such file.bc"
    unmarked = root / "no-extension"
    unmarked.write_bytes(bc.read_bytes())
    host = root / "ordinary.ll"
    host.write_text("define i32 @main() { ret i32 0 }\n")
    timed = dict(env, LLVOS_MPI_START_TIMEOUT_SECONDS="1")
    for tool, first, second, n, job in [(lli, bc, missing, 1, env), (alias, missing, source, 3, timed),
                                        (lli, unmarked, host, 1, timed)]:
        out, err = run([mpi, "-n", 1, tool, first, ":", "-n", n, tool, second],
                       env=job, success=False, limit=15)
        # With several blocked ranks the launcher can report its own cleanup
        # on stdout. No distributed entry may have run.
        check("result=" not in out and "MPI startup timed out" in err and
              "--llvos-per-rank" in err and "--llvos-broadcast" in err, (first, second, out, err))
        if missing in (first, second):
            check(str(missing) in err, err)

    # Conversely, no rank should enter MPI when the other file is ordinary.
    out, err = run([mpi, "-n", 1, lli, host, ":", "-n", 1, lli, missing],
                   env=timed, success=False, limit=12)
    check(not out and str(missing) in err and "MPI startup" not in err, (out, err))

    # An invalid timeout on one rank must still reach the input agreement.
    for value in ("0", "1s", "99999999999999999999"):
        out, err = run([mpi, "-n", 1, lli, bc, ":", "-n", 1, "env",
                        f"LLVOS_MPI_START_TIMEOUT_SECONDS={value}", lli, bc],
                       env=env, success=False, expected_exit=2, limit=12)
        check(not out and "rank 1" in err and "must be a positive integer" in err, err)


def ordinary_mpi(mpi, tools, env, root):
    # Exercise the user's own MPI initialization on the shared MPICH builds
    # used by both CI platforms. A static archive cannot be loaded by lli.
    libraries = (tools.parent / "llvos.link").read_text().splitlines()
    library = next((p for p in libraries if Path(p).name in ("libmpi.dylib", "libmpi.so")), None)
    if not library:
        return
    host = root / "mpi.ll"
    host.write_text("""declare i32 @MPI_Initialized(ptr)
declare i32 @MPI_Init(ptr, ptr)
declare i32 @MPI_Finalize()
define i32 @main() {
  %flag = alloca i32
  %rc = call i32 @MPI_Initialized(ptr %flag)
  %before = load i32, ptr %flag
  %initialized = call i32 @MPI_Init(ptr null, ptr null)
  %finalized = call i32 @MPI_Finalize()
  %a = or i32 %rc, %before
  %b = or i32 %initialized, %finalized
  %result = or i32 %a, %b
  ret i32 %result
}
""")
    out, err = run([mpi, "-n", 2, tools / "llvos-lli", f"--dlopen={library}", host],
                   env=dict(env, LLVOS_MPI_START_TIMEOUT_SECONDS="invalid"), limit=20)
    check(not out and not err, (out, err))


def main(tools, stock, mpi):
    cli, lli, assembler, opt = (tools / name for name in ("llvos", "llvos-lli", "llvos-as", "llvos-opt"))
    compat = tools.parent / "compat/bin"
    env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    env["PATH"] = f"{mpi.parent}:/usr/bin:/bin"
    examples = ROOT / "examples"
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        empty = root / "empty"
        empty.mkdir()
        count = 0

        def compare(src, n, command, o2=False, settings=None, replay=None, dump=None):
            nonlocal count
            capture = root / f"run-{count}"
            count += 1
            capture.mkdir()
            local = dict(env, **(settings or {}))
            reference, _ = run([cli, "--run-ref", src, n], env=local)
            options = {f"LLVOS_{family}_TRACE": str(capture)
                       for family in ("WINDOW", "PROTOCOL", "LIFETIME")}
            if dump:
                options["LLVOS_JIT_DUMP"] = str(dump)
            job = dict(local, LLVOS_TRACE="1", LLVOS_TIMING="1", **options)
            out, err = run([mpi, "-n", n, *command], env=job, cwd=empty, limit=60)
            check(rows(out) == rows(reference), (command, out, reference))
            policies = re.findall(r"LLVOS JIT rank=(\d+) policy=(O2|default)", err)
            check(sorted(policies) == [(str(r), "O2" if o2 else "default") for r in range(n)], err)
            check(err.count("LLVOS timing rank=") == n, err)
            check(not any(empty.iterdir()), command)
            report, _ = run([cli, "--check-traces", replay or src, n, capture, "--lifetime"],
                            env=local)
            check("verified" in report, report)
            return rows(out)

        # Clang's -O2 describes the producer of the worker. The distributed
        # JIT policy must still be independently selectable and replayable.
        fixture = ROOT / "tests/fixtures/clang"
        twice = root / "twice.llo"
        plain, fast = root / "twice.bc", root / "twice-o2.bc"
        for ir in ("linux.ll", "macos-o0.ll"):
            twice.write_text("llo 1\n" + (fixture / ir).read_text() + (fixture / "boot.llo").read_text().removeprefix("llo 1\n"))
            run([assembler, twice, "-o", plain], env=env)
            run([opt, "-O2", plain, "-o", fast], env=env)
            for program, o2 in [(twice, False), (plain, False), (fast, True)]:
                actual = compare(twice, 3, [lli, "--llvos-broadcast", program], o2, replay=program)
                check([actual[i % 3, i][0][1] for i in range(5)] == [0, 2, 4, 6, 8], actual)
                check(actual[0, 0][1:] == [(4, 20), (5, 0), (6, 2**64 - 2)], actual)

        src = examples / "llvm-worker.llo"
        bc, optimized = root / "plain.bc", root / "o2.bc"
        run([assembler, src, "-o", bc], env=env)
        run([opt, "-O2", bc, "-o", optimized], env=env)
        ordinary_mpi(mpi, tools, env, root)
        automatic_startup(mpi, lli, compat / "lli", env, root, src, bc)
        # A stdin stream is owned by rank zero. Only explicit distribution
        # is portable for multiple ranks with no shared input file.
        for n, flag, file in [(1, [], src), (3, ["--llvos-broadcast"], optimized)]:
            result = subprocess.run([mpi, "-n", str(n), lli, *flag, "-"], input=file.read_bytes(),
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env, timeout=30)
            ref, _ = run([cli, "--run-ref", src, n], env=env)
            check(result.returncode == 0 and not result.stderr and
                  rows(result.stdout.decode()) == rows(ref), result)
        for alias in ("/dev/stdin", "/dev/fd/0"):
            with optimized.open("rb") as stream:
                p = subprocess.run([lli, alias], stdin=stream, capture_output=True, env=env, timeout=30)
            ref, _ = run([cli, "--run-ref", src, 1], env=env)
            check(p.returncode == 0 and rows(p.stdout.decode()) == rows(ref), p)
        compare(src, 3, [lli, "--llvos-per-rank", bc])
        piped = root / "stdin-o2.bc"
        subprocess.run([opt, "-O2", "-o", piped], input=bc.read_bytes(), check=True, timeout=20)
        compare(src, 3, [lli, "--llvos-per-rank", piped], True)
        compare(src, 2, [lli, "--llvos-broadcast", bc],
                settings={"LLVOS_MPI_START_TIMEOUT_SECONDS": "unused"})
        compare(src, 3, [compat / "lli", src])
        compare(src, 3, [compat / "lli", "--llvos-broadcast", optimized], True)
        dump = root / "ir"
        dump.mkdir()
        for n in (1, 3, 5):
            for broadcast in ([], ["--llvos-broadcast"]):
                for file in (src, optimized):
                    streams = compare(src, n, [lli, *broadcast, file], file == optimized,
                                      replay=file, dump=dump if file == optimized and n == 5 else None)
                    check(streams[0, 0][-1] == (4, 20), streams)
                    if n == 5:
                        check([streams[i, i][0][1] for i in range(5)] == [0, 1, 3, 6, 10], streams)
        before = (dump / "rank-0.before.ll").read_text()
        after = (dump / "rank-0.after.ll").read_text()
        # The pinned O2 pipeline closes the triangular sum using i65.
        # Importing that artifact as a source worker would reject it.
        check("i65" not in before and "i65" in after, after[:1600])
        check(before.split("define i64 @llvos_entry_v1_1")[1] ==
              after.split("define i64 @llvos_entry_v1_1")[1], "orchestration changed")

        text = root / "optimized.ll"
        run([stock / "llvm-dis", optimized, "-o", text])
        compare(src, 3, [lli, "--jit-kind=orc", text], True)
        preserved = root / "preserved.bc"
        run([stock / "opt", "-O2", bc, "-o", preserved])
        compare(src, 3, [lli, preserved])
        run([stock / "opt", "-O2", optimized, "-o", preserved])
        compare(src, 3, [lli, "--llvos-broadcast", preserved], True)
        # No compiler, source, bitcode or interpreter in the executable's cwd or PATH.
        binary = root / "standalone"
        run([cli, preserved, "-o", binary], env=dict(env, LLVOS_PLACEMENT="invalid"))
        preserved.unlink()
        for n in (1, 3, 5):
            compare(src, n, [binary], True)

        # Explicit and implicit single-block entry labels lower identically.
        fixture = ROOT / "tests/fixtures/abi8-control"
        replica = fixture.parent / "replica.llo"
        run([cli, "--check-traces", replica, 1, fixture, "--lifetime"], env=env, success=False)
        for label in ("entry:\n", ""):
            one = root / "one.llo"
            one.write_text(replica.read_text().replace("entry:\n", label))
            one_bc = root / "one.bc"
            run([assembler, one, "-o", one_bc], env=env)
            values = compare(one, 1, [lli, one_bc], replay=one_bc)
            check([values[0, i][0][1] for i in range(2)] == [4, 4], values)

        for name, n, settings in [("control", 3, {}), ("floating", 3, {}),
                                  ("jacobi-f64", 2, {}), ("shared", 3, {}),
                                  ("sqrt-loop", 3, {}), ("leapfrog", 4, {}),
                                  ("wave", 3, {}), ("ssh", 2, {}), ("window-blocks", 3, {}),
                                  ("region-converge", 4, {"LLVOS_PLACEMENT": "1,1,3,0,3"}),
                                  ("decision", 4, {"LLVOS_PLACEMENT": "3,0,2,3,0"})]:
            source = examples / (name + ".llo")
            image = root / (name + ".bc")
            run([opt, "-O2", source, "-o", image], env=env)
            compare(source, n, [lli, "--llvos-broadcast", image], True, settings)
            compare(source, n, [lli, image], True, settings, replay=image)

        # More than one 16 KiB startup chunk. The second MPMD group
        # cannot open the file or find LLVM. Its launcher is relocated.
        many = root / "many.llo"
        tasks = [f"%g{i} = spawn @identity(i64 {i}) on 0\nwait %g{i}" for i in range(300)]
        many.write_text("llo 1\ndefine llo @boot() {\n" + "\n".join(tasks) + "\nret void\n}\n")
        large = root / "large.bc"
        run([assembler, many, "-o", large], env=env)
        check(large.stat().st_size > 16384, large.stat())
        remote = root / "remote"
        remote.mkdir()
        for target in ("llvos-lli", "llvos-run"):
            shutil.copyfile(tools / target, remote / target)
            (remote / target).chmod(0o755)
        missing = root / "missing"
        # A standalone pair must also work on the node that reads mixed
        # source. Its parent is not an SDK, even if a namesake file exists.
        (root / "llvos.llvm").write_text(f"{missing}\ncc\n")
        pair_env = {k: v for k, v in env.items() if k != "LLVM_CONFIG"}
        for file in (src, large):
            args = [mpi, "-n", 1, remote / "llvos-lli", "--llvos-broadcast", file, ":", "-n", 2, "env",
                    "LLVM_CONFIG=/missing", remote / "llvos-lli", "--llvos-broadcast", missing]
            out, err = run(args, cwd=empty, env=pair_env)
            ref, _ = run([cli, "--run-ref", file, 3], env=env)
            check(not err and rows(ref) == rows(out), (out[:350], err))

        def refuse(command, reason):
            out, err = run([mpi, *command], env=env, success=False, expected_exit=2, limit=20)
            check(not out and err.count(reason) == 1, (command, out, err))
            return err

        refuse(["-n", 3, "env", "LLVM_CONFIG=/missing", remote / "llvos-lli",
                "--llvos-broadcast", src], "Set LLVM_CONFIG")
        for flag in ([], ["--llvos-broadcast"]):
            refuse(["-n", 3, lli, *flag, ROOT / "tests/invalid/partial-cotangent.llo"], "close %second")
        refuse(["-n", 3, lli, "--llvos-broadcast", missing], "cannot open input")
        # All ranks must leave the JIT together on a dynamic bounds error,
        # including idle ranks that never own a piece of the read window.
        first = root / "past-end.llo"
        text_range = (examples / "window-blocks.llo").read_text().replace(
            "65536", "256").replace("ring 5", "ring 2").replace("mul i64 %k, 256", "add i64 %k, 1")
        first.write_text(text_range)
        past = root / "past-end.bc"
        run([opt, "-O2", first, "-o", past], env=env)
        number = next(i for i, line in enumerate(text_range.splitlines(), 1) if " from %" in line)
        for mode in (["--llvos-broadcast"], []):
            refuse(["-n", 3, lli, *mode, past],
                   f"line {number}: read window iteration 1, offset 1 count 256 outside slice of length 256")
        refuse(["-n", 1, lli, bc, ":", "-n", 1, "env", f"LLVOS_JIT_DUMP={missing}",
                lli, bc], "rank 1 preparation failed: cannot write")
        unknown = root / "undefined.llo"
        unknown.write_text(src.read_text().replace("spawn @triangular", "spawn @absent"))
        refuse(["-n", 2, lli, "--llvos-broadcast", unknown], "@absent")
        host = root / "host.ll"
        host.write_text("define i32 @main() { ret i32 0 }\n")
        refuse(["-n", 3, lli, "--llvos-broadcast", host], "expected distributed")
        malformed = root / "malformed.ll"
        malformed.write_text(text.read_text().replace("|IMAGE|1|1|2|", "|IMAGE|1|1|9|") + host.read_text())
        broken = root / "broken.bc"
        run([stock / "llvm-as", malformed, "-o", broken])
        # Bound JSON nesting before the native main thread enters Lean.
        deep = root / "deep.ll"
        for start in ("[", "{"):
            payload = "LLVOS|IMAGE|1|1|0|60000|" + start * 60000
            deep.write_text(f'@__llvos_program = private constant [{len(payload)} x i8] c"{payload}", '
                            'section "__DATA,__llvos"\n'
                            '@llvm.used = appending global [1 x ptr] [ptr @__llvos_program], '
                            'section "llvm.metadata"\n')
            packed = root / "deep.bc"
            run([stock / "llvm-as", deep, "-o", packed])
            for file in (deep, packed):
                for command in ([cli, "--check", file], [opt, "-O2", file, "-disable-output"]):
                    _, err = run(command, success=False, expected_exit=1)
                    check("image nested too deeply" in err, err)
                refuse(["-n", 2, lli, "--llvos-broadcast", file], "image nested too deeply")
        for bad, reason in [(missing, "cannot open input"), (broken, "unknown JIT policy"),
                            (host, "expected distributed"), (large, "inconsistent global program")]:
            err = refuse(["-n", 1, lli, "--llvos-per-rank", bc, ":", "-n", 1, lli,
                          "--llvos-per-rank", bad], reason)
            check("rank 1" in err and str(bad) in err and "--llvos-broadcast" in err, err)
        err = refuse(["-n", 1, lli, "--llvos-per-rank", missing, ":", "-n", 1, lli,
                      "--llvos-per-rank", optimized], "cannot open input")
        check("rank 0" in err and str(missing) in err, err)
        for flag in ([], ["--llvos-broadcast"]):
            refuse(["-n", 2, lli, *flag, broken], "unknown JIT policy")
        for first, second in [([lli, bc], [lli, optimized]),
                              ([lli, "--llvos-broadcast", bc], [lli, bc]),
                              ([binary], [lli, "--llvos-broadcast", optimized]),
                              ([lli, bc], [lli, large])]:
            refuse(["-n", 1, *first, ":", "-n", 1, *second], "inconsistent global program")
        reject = root / "reject"
        reject.mkdir()
        job = dict(env, LLVOS_LIFETIME_TRACE=str(reject), LLVOS_ARENA_LIMIT_BYTES="0")
        out, err = run([mpi, "-n", 3, lli, "--llvos-broadcast", optimized], env=job,
                       success=False, expected_exit=2)
        check(not out and "arena" in err, err)
        run([cli, "--check-lifetime-trace", optimized, 3, reject, "--rejected"], env=env)
        print(f"Matched {count} ORC jobs with replay, stdin, multi-chunk distribution and coordinated refusals")


if __name__ == "__main__":
    main(*(Path(path).absolute() for path in sys.argv[1:]))
