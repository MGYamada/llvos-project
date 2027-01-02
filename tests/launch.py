#!/usr/bin/env python3
"""Run a single linked image under different MPI placement and admission policies."""

import os
from pathlib import Path
import re
import sys
import tempfile
from time import perf_counter

from native import ROOT, check, rows, run


class Campaign:
    def __init__(self, directory, launcher, config):
        self.root = directory
        self.empty = directory / "empty"
        self.empty.mkdir()
        self.launcher = launcher.absolute()
        self.compiler = ROOT / ".lake/build/bin/llvos_model_tests"
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
        self.env["LLVOS_LINK_CONFIG"] = str(config.absolute())
        self.count = 0

    def build(self, name, source):
        path = self.root / (name + ".llo")
        exe = self.root / name
        path.write_text(source)
        # The link step must never capture the caller's launch configuration.
        run([self.compiler, path, "-o", exe], env=dict(self.env, LLVOS_PLACEMENT="invalid"))
        return path, exe

    def settings(self, **options):
        env = dict(self.env, **options)
        env["PATH"] = f"{self.launcher.parent}:/usr/bin:/bin"
        return env

    def launch(self, image, n, *, reject=None, **options):
        path, exe = image
        self.count += 1
        capture = self.root / f"capture-{self.count}"
        capture.mkdir()
        env = self.settings(**options)
        job = dict(env, LLVOS_TRACE="1", LLVOS_LIFETIME_TRACE=str(capture),
                   LLVOS_WINDOW_TRACE=str(capture), LLVOS_PROTOCOL_TRACE=str(capture))
        out, log = run([self.launcher, "-np", n, exe], cwd=self.empty, env=job,
                       success=reject is None, expected_exit=2 if reject else 0)
        check(not any(self.empty.iterdir()), "execution requires a clean working directory")
        if reject:
            check(not out and reject in log, (out, log))
            report, _ = run([self.compiler, "--check-lifetime-trace", path, n, capture,
                             "--rejected"], env=env)
            check(f"{n} finalizations" in report, report)
            for rank in range(n):
                life = (capture / f"rank-{rank}.llvlife").read_text().splitlines()[3:]
                check("ready 0 0 0 0" in life and not any(s.startswith("workers ") for s in life),
                      life)
                for suffix in ("llvtrace", "llvproto"):
                    check(len((capture / f"rank-{rank}.{suffix}").read_text().splitlines()) == 3,
                          "data activity before successful admission")
        else:
            baseline, _ = run([self.compiler, "--run-ref", path, n], env=env)
            check(rows(out) == rows(baseline), (path, n, out, baseline))
            report, _ = run([self.compiler, "--check-traces", path, n, capture, "--lifetime"], env=env)
            check(f"verified both protocols and lifetimes on {n} ranks" in report, report)
        return out, log, capture

    def disagree(self, image, key, first, second):
        exe = image[1]
        out, log = run([self.launcher, "-n", 1, "env", f"{key}={first}", exe,
                        ":", "-n", 1, "env", f"{key}={second}", exe], cwd=self.empty,
                       env=self.settings(), success=False, expected_exit=2)
        check(not out and "inconsistent global program" in log, (out, log))
        self.count += 1


def long_program(c):
    # The ticket issued at step 511 crosses the first function boundary.
    body = ["%first = spawn @identity(i64 %pid) on all"]
    for i in range(512):
        body.extend([f"%g{i} = spawn @identity(i64 {i}) on 0", f"%v{i} = wait %g{i}"])
    body.extend(["%values = wait %first", "%s = reduce.add i64 %values", "print i64 %s"])
    program = "\n".join(["system @s = ring 3", "define llo @boot() {", *body, "ret void", "}"])
    image = c.build("long", program)
    ir, _ = run([c.compiler, "--emit-llvm", image[0], 2, 0], env=c.env)
    check(ir.count("define internal void @part") == 3 and ir.count("call void @part") == 3, ir[-1500:])
    out, _, _ = c.launch(image, 2)
    check(rows(out) == {(0, 0): [(513, 3)]}, out)


def placements(c):
    source = (ROOT / "examples/mixed.llo").read_text().replace(
        "  ret void", "  %where = spawn @identity(i64 %rank) on all\n  wait %where\n  ret void")
    image = c.build("placement", source)
    for options, table in [({}, [0, 1, 2, 0, 1]), ({"LLVOS_PLACEMENT": "2,2,0,2,2"}, [2, 2, 0, 2, 2])]:
        out, log, capture = c.launch(image, 3, **options)
        expected = [f"rank={table[3]} pid=3 site=8 result=60", f"rank={table[0]} pid=0 site=5 result=10"]
        expected += [f"rank={rank} pid={pid} site=9 result={rank}" for pid, rank in enumerate(table)]
        check(rows(out) == rows("\n".join(expected)), (out, expected))
        for rank in range(3):
            events = (capture / f"rank-{rank}.llvproto").read_text().splitlines()[3:]
            roots = [int(s.split()[4]) for s in events if s.startswith("reduce ")]
            check(roots == [table[0], table[0]], roots)
            members = [int(s.split()[-2]) for s in events if s.startswith("join ")]
            check(members == [table.count(rank)] * 4, members)
        if options:
            check("rank=1 arena=3 elements=0" in log, log)
            _, err = run([c.compiler, "--check-traces", image[0], 3, capture, "--lifetime"],
                         env=c.env, success=False)
            check("different program image" in err, err)
    for table in ("2,2,0,2", "2,2,0,2,3"):
        c.launch(image, 3, reject="LLVOS_PLACEMENT", LLVOS_PLACEMENT=table)
    c.disagree(image, "LLVOS_PLACEMENT", "0,1,0,1,0", "1,1,0,1,0")
    c.disagree(image, "LLVOS_HOST_LIMIT_BYTES", "128", "136")
    c.disagree(image, "LLVOS_WINDOW_DISABLE", "shared", "rma")
    c.disagree(image, "LLVOS_PLACEMENT", "bad", "1,1,0,1,0")
    print("Placement, root translation, empty ranks and pre-split agreement passed", flush=True)


def large_group(c):
    lines = ["system @mesh = ring 1024", "define llo @boot() {",
             "%start = spawn @identity(i64 %pid) on all", "%x0 = wait %start"]
    for i in range(16):
        lines.extend([f"%l{i} = iexchange i64 %x{i} to next",
                      f"%r{i} = iexchange i64 %x{i} to prev",
                      f"%a{i} = wait %l{i}", f"%b{i} = wait %r{i}",
                      f"%g{i} = spawn @square(i64 %a{i}) on all", f"%x{i+1} = wait %g{i}"])
    lines.extend(["%end = reduce.add i64 %x16", "print i64 %end", "ret void", "}"])
    path, exe = c.build("large-group", "\n".join(lines))
    ir, _ = run([c.compiler, "--emit-llvm", path, 1, 0], env=c.env)
    check(ir.count("call void %spawn(") == 17 and ir.count("@pids = private constant") == 1,
          "expected one callback per group sharing a single PID table")
    # Time the entire job including MPI startup. The result is a sum over
    # a permutation of all PIDs, each squared sixteen times.
    start = perf_counter()
    out, _ = run([c.launcher, "-np", 1, exe], cwd=c.empty, env=c.settings())
    elapsed = perf_counter() - start
    c.count += 1
    total = sum(pow(pid, 2**16, 2**64) for pid in range(1024)) % 2**64
    check(rows(out) == {(0, 0): [(49, total)]}, out)
    print(f"1024 PIDs, 16 rounds, one rank in {elapsed:.3f} s including startup", flush=True)


def short_windows(c):
    source = """system @clients = ring 2
define llo @boot() {
  %a = alloc i64 2 across all
  %w = borrow.window write %a from 0 count 1 on 1
  window.put i64 7 to %w
  close %w
  %r = borrow.window read %a from 0 count 1 on 1
  %s = window.sum i64 %r
  close %r
  print i64 %s
  release %a
  ret void
}
"""
    auto = c.build("short", source)
    messages = c.build("short-messages", source.replace("on 1", "on 1 via messages"))
    rma = c.build("short-rma", source.replace("on 1", "on 1 via rma"))
    for n in (4, 2):
        _, log, chosen = c.launch(auto, n)
        check(log.count("owner=0 elements=1 route=messages") == 2, log)
        _, _, explicit = c.launch(messages, n)
        for rank in range(n):
            # Identical generated code rules out extra work in the default
            # route without a wall-clock assertion on a shared test host.
            ir, _ = run([c.compiler, "--emit-llvm", auto[0], n, rank], env=c.env)
            forced_ir, _ = run([c.compiler, "--emit-llvm", messages[0], n, rank], env=c.env)
            check(ir == forced_ir, f"short read/write IR differs on rank {rank} of {n}")
            name = f"rank-{rank}.llvtrace"
            events = (chosen / name).read_text().splitlines()[3:]
            check(events == (explicit / name).read_text().splitlines()[3:], events)
            check(not any(s.startswith(("create ", "fence-", "free ")) for s in events), events)

    _, log, _ = c.launch(auto, 2, LLVOS_WINDOW_DISABLE="messages")
    check(log.count("owner=0 elements=1 route=rma") == 2, log)
    _, log, forced = c.launch(rma, 2)
    check(log.count("owner=0 elements=1 route=rma") == 2, log)

    # Adapter 4 chose RMA on this same unqualified source. Replay the
    # forced run with its original auto program and all five image revisions.
    header = (chosen / "rank-0.llvtrace").read_text().splitlines()[2]
    replay = [c.compiler, "--check-traces", auto[0], 2, forced, "--lifetime"]
    for version in (4, 5, 6, 7, 8):
        for path in forced.glob("*.llv*"):
            lines = path.read_text().splitlines()
            lines[2] = header.replace('"version":9}', '"version":%d}' % version)
            path.write_text("\n".join(lines) + "\n")
        run(replay, env=c.env, success=version == 4)

    # Both fragments are on one remote rank. Only the second fragment
    # should enter the MPI window, at its nonzero offset.
    mixed = source.replace("ring 2", "ring 3").replace("i64 2 across", "i64 196 across")
    mixed = mixed.replace("from 0 count 1 on 1", "from 2 count 129 on 2")
    _, log, _ = c.launch(c.build("threshold", mixed), 2, LLVOS_PLACEMENT="0,0,1")
    check(log.count("owner=0 elements=64 route=messages") == 2, log)
    check(log.count("owner=0 elements=65 route=rma") == 2, log)
    print("Short reads and writes, mixed Window routes and archived replay passed", flush=True)


def limits(c):
    image = c.build("memory", (ROOT / "examples/memory.llo").read_text())
    path, exe = image
    env = c.settings(LLVOS_HOST_LIMIT_BYTES="63")
    reference, _ = run([c.compiler, "--run-ref", path, 2], env=env)
    check(re.findall(r"result=(\d+)", reference) == ["8", "14", "72"], reference)
    _, err = run([c.compiler, "--emit-llvm", path, 2, 0], env=env, success=False)
    check("needs 64 arena bytes" in err, err)
    c.launch(image, 2, LLVOS_HOST_LIMIT_BYTES="63", reject="needs 64 arena bytes")
    c.launch(image, 2, LLVOS_HOST_LIMIT_BYTES="064", LLVOS_ARENA_LIMIT_BYTES="032")

    _, err = run([c.compiler, "--run-ref", path, "1_0"], env=c.env, success=False)
    check("unsigned integer" in err, err)
    for key in ("LLVOS_HOST_LIMIT_BYTES", "LLVOS_ARENA_LIMIT_BYTES"):
        out, err = run([c.launcher, "-np", 2, exe], env=c.settings(**{key: "1_0"}),
                       success=False, expected_exit=2)
        check(not out and key in err, (out, err))
        c.count += 1
    print("Checked decimal inputs and reference, offline and MPI admission", flush=True)


def admission(c):
    shared = (ROOT / "examples/shared.llo").read_text()
    for name, source in [("shared", shared), ("rma", shared.replace("alloc.shared", "alloc"))]:
        image = c.build(name, source)
        c.launch(image, 2, LLVOS_ARENA_LIMIT_BYTES="80", LLVOS_HOST_LIMIT_BYTES="128",
                 reject="host led by rank 0 needs 136")
        out, log, _ = c.launch(image, 2, LLVOS_ARENA_LIMIT_BYTES="80", LLVOS_HOST_LIMIT_BYTES="136")
        expected = "shared" if name == "shared" else "messages"
        check("result=154" in out and f"route={expected}" in log, log)
        sizes = sorted(map(int, re.findall(r"arena=0 elements=(\d+)", log)))
        check(sizes == [7, 10], sizes)
        _, log, _ = c.launch(image, 2, LLVOS_WINDOW_DISABLE=name)
        check("route=messages" in log and f"route={name}" not in log, log)
        c.launch(image, 2, LLVOS_WINDOW_DISABLE=f"{name},messages", reject="cannot reach")
        forced = c.build(f"force-{name}", source.replace("read %buffer on 4",
                                                         f"read %buffer on 4 via {name}"))
        c.launch(forced, 2, LLVOS_WINDOW_DISABLE=name, reject="cannot reach")
        # Even a forced remote route is unnecessary for colocated PIDs.
        c.launch(forced, 1, LLVOS_WINDOW_DISABLE="rma,shared,messages")
    additive = c.build("additive", (ROOT / "examples/cotangent.llo").read_text())
    c.launch(additive, 2, LLVOS_WINDOW_DISABLE="messages", reject="cannot reach")
    disjoint = """define llo @boot() {
  %a = alloc i64 17 across all
  release %a
  %b = alloc.shared i64 17 across all
  release %b
  ret void
}
"""
    reuse = c.build("reuse", disjoint)
    _, _, capture = c.launch(reuse, 2, LLVOS_HOST_LIMIT_BYTES="136")
    life = capture / "rank-1.llvlife"
    events = life.read_text().splitlines()
    releases = [s for s in events if s.startswith("host-release ")]
    check(len(releases) == 2, releases)
    events.remove(releases[0])
    life.write_text("\n".join(events) + "\n")
    _, error = run([c.compiler, "--check-lifetime-trace", reuse[0], 2, capture],
                   env=c.settings(LLVOS_HOST_LIMIT_BYTES="136"), success=False)
    check("host-release" in error, error)
    overlapping = disjoint.replace("  release %a\n", "").replace(
        "  release %b", "  release %a\n  release %b")
    c.launch(c.build("overlap", overlapping), 2, LLVOS_HOST_LIMIT_BYTES="136",
             reject="needs 272 arena bytes")
    print("Host admission, disjoint allocations, message fallback and route vetoes passed", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="llvos-launch-") as tmp:
        campaign = Campaign(Path(tmp), *map(Path, sys.argv[1:]))
        long_program(campaign)
        placements(campaign)
        large_group(campaign)
        limits(campaign)
        admission(campaign)
        short_windows(campaign)
        print(f"Passed {campaign.count} MPI launches under different launch policies")
