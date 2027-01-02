#!/usr/bin/env python3
"""Opt-in two-kernel LLVOS qualification. See docs/multihost.md."""

import argparse
from collections import Counter
from dataclasses import asdict
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile
import time

from apple_mpi import Guest, MPI, OFI, execute, identify, launch
from host_replay import damaged
import lifetime_profile
from native import ROOT, check, rows, run
import protocol_profile
import window_profile


COMPILER = ROOT / ".lake/build/bin/llvos_model_tests"
PROJECT = Path("/opt/llvos")
BUILD = PROJECT / "build/native/tests/model"
LAYOUTS = [(1,), (2,), (1, 1), (2, 1)]
TRACES = ("WINDOW", "PROTOCOL", "LIFETIME", "HOST")
PROBES = {"window": "mpi", "protocol": "protocol", "lifetime": "lifetime", "fp": "protocol"}
SUITE = 8
JIT_KEYS = ("lli", "profile-lli", "linked-lli", "parameters-lli", "device-split-lli")
PARAMETERS = ("N", "M", "seed", "enabled")
POLICIES = {
    "moved": {"LLVOS_PLACEMENT": "2,2,0,2,2", "LLVOS_HOST_LIMIT_BYTES": "40"},
    "decision": {"LLVOS_PLACEMENT": "3,0,2,3,0"},
    "parity": {"LLVOS_PLACEMENT": ",".join(map(str, protocol_profile.floating_ranks(3)))},
    "fallback": {"LLVOS_WINDOW_DISABLE": "rma"},
    **{f"limit{n}": {"LLVOS_HOST_LIMIT_BYTES": str(n)} for n in (79, 80, 111, 112)},
}
BASE_ENV = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}


def source(name):
    if name == "grid-periodic":
        return source("grid").replace("grid 2 3", "grid 2 3 periodic rows")
    if name == "placed":
        return source("mixed").replace(
            "  ret void", "  %where = spawn @identity(i64 %rank) on all\n  wait %where\n  ret void")
    if name == "split-reverse":
        return source("split").replace("  close %updates\n  close %extra",
                                       "  close %extra\n  close %updates")
    if name == "window-probe":
        return window_profile.SOURCE
    if name == "fp-pairs":
        return protocol_profile.FP_SOURCE
    if name == "protocol-probe":
        return "\n".join(line for line in source("protocol").splitlines()
                         if "print" not in line or "%sum1" in line) + "\n"
    if name == "forced":
        return re.sub(r" on ([14])\n", r" on \1 via shared\n", source("shared"))
    if name == "late":
        return source("hello").replace("on all", "on 2")
    if name == "reversed":
        return source("cotangent").replace("  close %many\n", "").replace(
            "  close %extra", "  close %extra\n  close %many")
    if name == "shared-add":
        return source("cotangent").replace("alloc i64", "alloc.shared i64")
    if name == "chunked":
        return """system @cells = ring 2
define llo @boot() {
  %data = alloc i64 131082 across all
  %w = borrow.window write %data from 2 count 65537 on 1 via rma
  window.put i64 3 to %w
  close %w
  %r = borrow.window read %data from 2 count 65537 on 1 via messages
  %sum = window.sum i64 %r
  close %r
  release %data
  print i64 %sum
  ret void
}
"""
    return (ROOT / "examples" / (name + ".llo")).read_text()


def boot_arguments(length, binding):
    if binding is not None:
        check(length is None and len(binding) == len(PARAMETERS), binding)
        return [f"--llvos-arg={name}={value}" for name, value in zip(PARAMETERS, binding)]
    return [] if length is None else [f"--llvos-arg=N={length}"]


def check_cache(log, count, expected):
    records = Counter()
    for line in log.splitlines():
        match = re.fullmatch(r"LLVOS (cache|phases|timing) rank=(\d+) (.*)", line)
        check(match, line)
        kind, rank, details = match.groups()
        records[kind, int(rank)] += 1
        if kind == "cache":
            phase = "load" if expected == "hit" else "compile"
            check(details.startswith(f"status={expected} lookup_ms=") and f" {phase}_ms=" in details, line)
    check(records == Counter((k, r) for k in ("cache", "phases", "timing") for r in range(count)), log)


def lines(directory, rank, suffix):
    return (directory / f"rank-{rank}.{suffix}").read_text().splitlines()


def measure(directory, placement, shared, veto):
    """Independently count remote origins and check each VM's actual identity."""
    totals = Counter()
    hosts = [guest.name for guest in placement]
    domains = [hosts.index(host) for host in hosts] if shared else []
    versions, votes = set(), []
    for r, guest in enumerate(placement):
        profile = lines(directory, r, "llvhost")
        check(json.loads(profile[1]) == domains, (hosts, profile[1]))
        fields = {}
        for row in profile[3:-1]:
            key, _, _, *data = row.split()
            fields[key] = bytes(map(int, data)).decode()
        check(fields["hostname"] == fields["processor"] == guest.hostname and
              fields["boot"] == guest.boot and fields["fi-provider"] == OFI["FI_PROVIDER"], fields)
        versions.add(" ".join(fields["library"].split()))
        for row in lines(directory, r, "llvlife")[3:-1]:
            op, _, _, *args = row.split()
            if op == "ready":
                votes.append([int(x) for x in args])
            if op == "arena" and args[0] == "0":
                totals["empty_arenas"] += 1
            if op in ("request", "finalized", "comm-free", "map-free", "rma-free", "jit-free"):
                totals[op] += 1
        if veto:
            for suffix in ("llvproto", "llvtrace"):
                check(len(lines(directory, r, suffix)) == 3, "user work after rejection")
            continue
        for row in lines(directory, r, "llvproto")[3:-1]:
            op, _, _, *args = row.split()
            if op == "isend" and hosts[int(args[4])] != hosts[r]:
                totals["exchange"] += 1
            if op == "fp-isend" and hosts[int(args[3])] != hosts[r]:
                totals[{"1": "fp_send32", "2": "fp_send64"}[args[6]]] += 1
            if op == "fp-add":
                totals["fp_add"] += 1
            if op in ("flow-receive", "flow-confirm") and hosts[int(args[1])] != hosts[r]:
                totals[op] += 1
            if op == "flow-sync":
                totals[op] += 1
            if op in ("reduce", "root"):
                totals[op] += 1
        for row in lines(directory, r, "llvtrace")[3:-1]:
            op, _, _, *args = row.split()
            if op == "apply":
                totals["updates"] += 1
            if op in ("slice-input", "slice-output") and hosts[r] != hosts[int(args[0])]:
                totals[op] += int(args[2])
            if op not in ("load", "store", "send", "get", "put"):
                continue
            peer = int(args[0])
            if op in ("load", "store"):
                check(hosts[r] == hosts[peer], row)
                if peer != r:
                    totals["mapped_" + op] += 1
            elif hosts[r] != hosts[peer]:
                if op == "send":
                    totals[{"1": "messages", "2": "partials"}[args[1]]] += 1
                else:
                    totals[op] += 1
    n = len(hosts)
    check(versions == {"MPICH Version: 5.0.3"}, versions)
    expected = [[1, 1]] * n
    if veto:
        expected = [[0, 0]] * n
        if veto == "budget":
            expected[1] = [1, 0]
    check(votes == expected, votes)
    check(totals["finalized"] == n and totals["jit-free"] == sum(v[0] for v in votes), totals)
    check(totals["comm-free"] == (n if shared else 0), totals)
    return dict(hosts=hosts, domains=domains, mpi=versions.pop(), votes=votes, counts=dict(totals))


def check_decisions(name, capture, out):
    """Check the participants and generations independently of the Lean replay."""
    if name == "decision":
        bits = [1, 1, 0]
        participants = (0, 1, 2, 3)
        check(rows(out) == {(3, 0): [(5, 20)]}, out)
        roots = [int(s.split()[-1]) for s in lines(capture, 3, "llvproto")[3:-1]
                 if s.startswith("root ")]
        check(roots == [5, 10, 20], roots)
    else:
        bits = [1]
        participants = (0, 3)
        check(rows(out) == {(r, r): [(0, r)] for r in range(3)}, out)
    for r in range(4):
        events = lines(capture, r, "llvproto")[3:-1]
        sync = [tuple(map(int, s.split()[3:])) for s in events if s.startswith("flow-sync ")]
        check(sync == (list(enumerate(bits)) if r in participants else []), (r, sync))
        if name == "decision" and r == 1:
            check(not any(s.startswith("published ") for s in events), "rank 1 should have no PID")


def check_short_windows(name, counts, revision, disabled):
    """The memory and split examples read three short remote fragments."""
    writes = int(name != "memory")
    # Image 5 introduced the short-fragment policy. The same checker also
    # replays older images with the original RMA-first policy.
    if revision >= 5 or disabled == "rma":
        expected = (3 + writes, 0, 0)
    else:
        expected = (0, 3, writes)
    check((counts["messages"], counts["get"], counts["put"]) == expected, counts)
    check(counts["partials"] == 1 + writes and counts["updates"] == 4 * (1 + writes), counts)


def check_mixed(capture, n):
    """Reconstruct the five-PID ring and both writes to each ordinary word."""
    # Six words split among five PIDs give PID zero one extra word.
    words = [[] for _ in range(n)]
    for index, pid in enumerate([0, 0, 1, 2, 3, 4]):
        words[pid % n].append(3 if 1 <= index < 5 else 0)
    for rank in range(n):
        pids = range(rank, 5, n)
        expected = Counter()
        for pid in pids:
            for direction, step in enumerate((1, -1)):
                target = (pid + step) % 5
                if target % n != rank:
                    expected[direction, pid, target, target % n, pid] += 1
        sends, partials = Counter(), []
        for row in lines(capture, rank, "llvproto")[3:-1]:
            kind, _, _, *args = row.split()
            if kind == "isend":
                _, direction, pid, target, peer, _, _, word = map(int, args)
                sends[direction, pid, target, peer, word] += 1
            if kind == "reduce":
                partials.append(int(args[-1]))
        check(sends == expected, (rank, sends, expected))
        check(partials == [sum((pid + 1) % 5 for pid in pids)], (rank, partials))
        observed = []
        for row in lines(capture, rank, "llvtrace")[3:-1]:
            kind, _, _, *args = row.split()
            if kind == "apply":
                observed.append(tuple(map(int, args[1:])))
        # Both the five writers and the extra root contribute 10 per word.
        updates = [(offset, x + prior, 10, x + prior + 10)
                   for prior in (0, 10) for offset, x in enumerate(words[rank])]
        check(observed == updates, (rank, observed, updates))


def probe_calls(probe, capture, n):
    if probe == "lifetime":
        lifetime_profile.compare(capture, n)
    elif probe == "fp":
        protocol_profile.check_floating(capture, n)
    else:
        suffix, expected = {"window": ("llvtrace", window_profile.expected_calls),
                            "protocol": ("llvproto", protocol_profile.expected_calls)}[probe]
        for rank in range(n):
            actual = lines(capture, rank, "pmpi")
            want = expected(lines(capture, rank, suffix)[3:-1])
            check(actual == want, (rank, actual, want))
    return sum(len(lines(capture, rank, "pmpi")) for rank in range(n))


def digest(guest, path):
    return execute(guest.name, "sha256sum", path).split()[0]


class Campaign:
    def __init__(self, args):
        self.replaying = args.replay is not None
        if self.replaying:
            self.out = args.replay.resolve()
            self.report = json.loads((self.out / "report.json").read_text())
            check(self.report.get("complete"), "incomplete campaign")
            check(self.report.get("suite", 1) in range(1, SUITE + 1), "unknown VM suite")
            self.guests = [Guest(**g) for g in self.report["guests"]]
            self.limit = self.report["timeout_seconds"]
            self.checked = 0
            return
        self.out = args.output.resolve() / args.name
        self.out.mkdir(mode=0o700, parents=True)
        self.work = Path("/tmp") / ("llvos-" + args.name)
        self.empty = self.work / "empty"
        self.limit = args.timeout
        self.guests = [identify(name) for name in args.guests]
        for key in ("ip", "boot", "hostname"):
            check(len({getattr(g, key) for g in self.guests}) == 2, f"same {key}")
        self.leader = self.guests[0].name
        self.report = dict(suite=SUITE, guests=list(map(asdict, self.guests)), environment=OFI,
                           timeout_seconds=self.limit, binaries={}, jobs=[])
        for guest in self.guests:
            execute(guest.name, "mkdir", "-m", "700", self.work)
            execute(guest.name, "mkdir", "-m", "700", self.empty)
        for path in ("lib/libmpi.so.12", "bin/hydra_pmi_proxy"):
            hashes = {digest(g, MPI / path) for g in self.guests}
            check(len(hashes) == 1, (path, hashes))
            self.report[path] = hashes.pop()
        self.report["hydra"] = execute(self.leader, MPI / "bin/mpiexec", "-version")
        self.report["kernel"] = [execute(g.name, "uname", "-rm") for g in self.guests]
        self.report["lean"] = execute(self.leader, "/opt/lean/bin/lean", "--version")
        self.report["llvm"] = execute(self.leader, "/opt/llvm/bin/llvm-config", "--version")
        self.report["llvos"] = execute(self.leader, PROJECT / ".lake/build/bin/llvos_model_tests", "--version")
        version, _ = run([COMPILER, "--version"], env=BASE_ENV)
        check(version.strip() == self.report["llvos"], "host and guest versions differ")
        self.save()

    def save(self):
        (self.out / "report.json").write_text(json.dumps(self.report, indent=2) + "\n")

    def transfer(self, binary):
        # No common filesystem. Verify both copies after crossing the VM boundary.
        with tempfile.TemporaryDirectory(dir=self.out) as tmp:
            transfer = Path(tmp) / binary.name
            run(["container", "cp", f"{self.leader}:{binary}", transfer], limit=self.limit)
            run(["container", "cp", transfer, f"{self.guests[1].name}:{binary}"], limit=self.limit)
            execute(self.guests[1].name, "chmod", "755", binary)
        hashes = {g.name: digest(g, binary) for g in self.guests}
        check(len(set(hashes.values())) == 1, hashes)
        return hashes

    def executable(self, key):
        # Preserve the suite 5 capture key so earlier jobs still replay.
        return self.work / ("llvos-lli" if key in JIT_KEYS else key)

    def prepare(self, name, key, probe, delivery):
        src = self.out / (key + ".llo")
        binary = self.executable(key)
        if key in self.report["binaries"]:
            return binary
        src.write_text(source(name))
        run(["container", "cp", src, f"{self.leader}:{self.work / src.name}"])
        identity = dict(source=hashlib.sha256(src.read_bytes()).hexdigest())
        program = self.work / src.name
        if delivery:
            bc = self.work / (key + ".bc")
            level = "-O2"
            if key.startswith("linked-"):
                # Keep the original single-file source for independent
                # reference execution and replay of the linked image.
                ir, marker, boot = src.read_text().partition("define llo")
                check(marker and ir, src)
                entry = self.work / (key + "-entry.llo")
                library = self.work / (key + "-worker.ll")
                for path, data in ((entry, marker + boot), (library, ir)):
                    copy = self.out / path.name
                    copy.write_text(data)
                    run(["container", "cp", copy, f"{self.leader}:{path}"])
                worker = library.with_suffix(".bc")
                execute(self.leader, "/opt/llvm/bin/llvm-as", library, "-o", worker)
                program = self.work / (key + "-linked.bc")
                execute(self.leader, BUILD / "bin/llvos-link", entry, worker, "-o", program)
                level = "-O3"
            execute(self.leader, BUILD / "bin/llvos-opt", level, program, "-o", bc)
            identity["bitcode"] = digest(self.guests[0], bc)
            if delivery != "deployed":
                runner = self.work / "llvos-run"
                execute(self.leader, "cp", "-L", BUILD / "bin/llvos-lli", binary)
                execute(self.leader, "cp", BUILD / "bin/llvos-run", runner)
                identity["runner"] = self.transfer(runner)
                identity["sha256"] = self.transfer(binary)
                self.report["binaries"][key] = identity
                return binary
            program = bc
        link = BUILD / "llvos.link"
        if probe:
            obj = PROBES[probe] + "_probe"
            flags = execute(self.leader, "cat", link).splitlines()
            flags.insert(1, str(BUILD / f"CMakeFiles/llvos_{obj}.dir/__/{obj}.c.o"))
            link = self.work / (key + ".link")
            (self.out / link.name).write_text("\n".join(flags) + "\n")
            run(["container", "cp", self.out / link.name, f"{self.leader}:{link}"])
        execute(self.leader, "env", f"LLVOS_LINK_CONFIG={link}", PROJECT / ".lake/build/bin/llvos_model_tests",
                program, "-o", binary, limit=self.limit)
        identity["sha256"] = self.transfer(binary)
        self.report["binaries"][key] = identity
        return binary

    def job(self, key, name, slots, probe, veto=None, fault=None, plain=False, policy=None,
            delivery=None, length=None, binding=None, cache=None):
        settings = POLICIES[policy] if policy else {}
        label = "-".join(filter(None, (key, "+".join(map(str, slots)), veto, fault,
                                      "plain" if plain else None, policy, delivery,
                                      f"N{length}" if length is not None else None,
                                      "_".join(map(str, binding)) if binding else None, cache)))
        if self.replaying:
            stored = self.report["jobs"][self.checked]
            check(stored.get("policy", {}) == settings, f"wrong launch policy in {label}")
            check(stored.get("delivery") == delivery, f"wrong delivery in {label}")
            check(stored.get("length") == length, f"wrong boot argument in {label}")
            check(stored.get("binding") == binding and stored.get("cache") == cache,
                  f"wrong parameters or cache state in {label}")
            check((stored["label"], stored["name"], stored["binary"], tuple(stored["slots"]),
                   stored["probe"], stored["veto"], stored["fault"], stored["plain"]) ==
                  (label, name, key, slots, probe, veto, fault, plain), label)
            copy = dict(stored)
            self.verify(copy)
            check(copy == stored, f"replay result changed in {label}")
            self.checked += 1
            return
        exe = self.prepare(name, key, probe, delivery)
        arguments = boot_arguments(length, binding)
        if key in JIT_KEYS:
            suffix = {"source": ".llo", "bitcode": ".bc", "missing": ".missing",
                      "corrupt": ".corrupt.bc"}[delivery]
            path = self.work / (key + suffix)
            if delivery == "corrupt":
                ir = self.work / "corrupt.ll"
                execute(self.leader, "/opt/llvm/bin/llvm-dis", self.work / "lli.bc", "-o", ir)
                execute(self.leader, "sed", "-i", "s/|P|2|/|P|9|/", ir)
                execute(self.leader, "/opt/llvm/bin/llvm-as", ir, "-o", path)
            execute(self.guests[1].name, "test", "!", "-e", path)
            if delivery == "missing":
                execute(self.leader, "test", "!", "-e", path)
            else:
                execute(self.leader, "test", "-f", path)
            arguments = ["--llvos-broadcast", *arguments, path]
        capture = self.out / label
        capture.mkdir()
        target = self.work / label
        placement = [g for g, count in zip(self.guests, slots) for _ in range(count)]
        for guest in self.guests[:len(slots)]:
            execute(guest.name, "mkdir", "-m", "700", target)
        env = {} if plain else {f"LLVOS_{key}_TRACE": target for key in TRACES}
        env.update(settings)
        if cache:
            # Same pathname, different root filesystems on the two nodes.
            env.update(LLVOS_JIT_CACHE=self.work / (key + "-cache"), LLVOS_TIMING="1")
        if veto == "budget":
            env["LLVOS_ARENA_LIMIT_BYTES"] = 64
        if probe == "lifetime":
            env["LLVOS_TEST_PROFILE"] = target
            if fault:
                env["LLVOS_TEST_LIFETIME"] = fault
        if probe == "protocol":
            env["LLVOS_TEST_PROTOCOL"] = fault or "ok"
        if probe == "fp":
            env["LLVOS_TEST_PROTOCOL"] = "fp"
        if fault == "put":
            env["LLVOS_TEST_PUT"] = 1
        if fault == "partials":
            env["LLVOS_TEST_SWAP"] = 1
        start = time.monotonic()
        codes, out, err = launch(self.guests, slots, exe, env, self.empty, self.limit, arguments)
        job = dict(label=label, name=name, binary=key, probe=probe, plain=plain,
                   slots=slots, codes=codes, stdout=out, stderr=err, policy=settings,
                   seconds=round(time.monotonic() - start, 3), veto=veto, fault=fault)
        if delivery:
            job["delivery"] = delivery
        if length is not None:
            job["length"] = length
        if binding is not None:
            job["binding"] = binding
        if cache:
            job["cache"] = cache
        self.report["jobs"].append(job)
        self.save()
        check(codes == [2 if veto else 0] + [0] * len(slots), job)
        for guest in self.guests[:len(slots)]:
            check(not execute(guest.name, "ls", "-A1", self.empty), "job wrote to its working directory")
            extensions = [] if plain or veto == "input" else ["llvhost", "llvlife", "llvproto", "llvtrace"]
            if probe:
                extensions.append("pmpi")
            expected = {f"rank-{rank}.{ext}" for rank, g in enumerate(placement) if g == guest
                        for ext in extensions}
            actual = execute(guest.name, "ls", "-A1", target)
            check(set(actual.splitlines()) == expected, (actual, expected))
            run(["container", "cp", f"{guest.name}:{target}/.", capture], limit=self.limit)
            for filename in expected:
                check((capture / filename).stat().st_mode & 0o077 == 0,
                      f"non-private capture {label}/{filename}")
        self.verify(job)
        self.save()

    def verify(self, job):
        name, label, probe = job["name"], job["label"], job["probe"]
        veto, fault = job["veto"], job["fault"]
        out, err = job["stdout"], job["stderr"]
        slots = tuple(job["slots"])
        placement = [g for g, count in zip(self.guests, slots) for _ in range(count)]
        n = len(placement)
        capture = self.out / label
        src = self.out / (job["binary"] + ".llo")
        identity = self.report["binaries"][job["binary"]]
        digests = identity["sha256"]
        check(set(digests) == {g.name for g in self.guests} and len(set(digests.values())) == 1,
              "inconsistent binary hashes")
        check(hashlib.sha256(src.read_bytes()).hexdigest() == identity["source"], src)
        if job["binary"].startswith("linked-"):
            base = job["binary"]
            ir = (self.out / (base + "-worker.ll")).read_bytes()
            boot = (self.out / (base + "-entry.llo")).read_bytes()
            check(ir + boot == src.read_bytes(), "linked inputs differ from the reference")
        if "cache" in job:
            check_cache(err, n, job["cache"])
            err = ""
        check(job["codes"] == [2 if veto else 0] + [0] * len(slots), job)
        if job["binary"] in JIT_KEYS:
            runner = identity["runner"]
            check(set(runner) == set(digests) and len(set(runner.values())) == 1, runner)
            if veto == "input":
                reason = {"missing": "cannot open input", "corrupt": "unknown JIT policy"}[job["delivery"]]
                check(not out and err.count(reason) == 1 and not any(capture.iterdir()), job)
                job["verification"] = "rank zero read failure before image agreement"
                return
        if job["plain"]:
            baseline = label.removesuffix("-plain")
            traced = next(x for x in self.report["jobs"] if x["label"] == baseline)
            check(rows(out) == rows(traced["stdout"]) and
                  Counter(err.splitlines()) == Counter(traced["stderr"].splitlines()), job)
            check(not list(capture.glob("*.llv*")), label)
            for r in range(n):
                check(lines(self.out / baseline, r, "pmpi") == lines(capture, r, "pmpi"), (label, r))
            job["verification"] = "PMPI lifetime calls unchanged with all LLVOS recorders off"
            print(f"{label}  {job['verification']}", flush=True)
            return
        args = boot_arguments(job.get("length"), job.get("binding"))
        multi = [COMPILER, "--check-multihost-traces", src, n, capture, *args]
        env = dict(BASE_ENV, **job.get("policy", {}))
        if veto:
            reason = {"forced": "cannot reach all owners", "budget": "needs 80 arena bytes",
                      "host": f"host led by rank 0 needs {80 if n == 2 else 112} arena bytes",
                      "late": "outside system of size 2"}[veto]
            check(out == "" and reason in err, job)
            report, _ = run(multi + ["--rejected"], env=env)
        else:
            reference, _ = run([COMPILER, "--run-ref", src, n, *args], env=env)
            check(rows(out) == rows(reference) and not err, (job, reference))
            job["reference"] = reference
            if fault:
                _, report = run(multi, success=False, env=env)
                reason = {"swap": "value expected 0, got 2", "sum": "value expected 721, got 722",
                          "put": "expected 5, got 4", "partials": "expected 1, got 2",
                          "peer-thread": "MPI main thread"}[fault]
                check(reason in report, report)
                if fault == "peer-thread":
                    check("rank 1" in report, report)
                    for r in range(n):
                        check(lines(capture, r, "pmpi")[-2:] == ["finalize", "finalized"], r)
            elif len(slots) == 1:
                report, _ = run([COMPILER, "--check-traces", src, n, capture, "--lifetime", *args], env=env)
                _, message = run(multi, success=False, env=env)
                check("at least two distinct hosts" in message, message)
            else:
                report, _ = run(multi, limit=self.limit, env=env)
        job["verification"] = report.strip()
        domains = "alloc.shared i64" in src.read_text() or "LLVOS_HOST_LIMIT_BYTES" in env
        job.update(measure(capture, placement, domains, veto))
        if probe and not fault:
            job["pmpi_records"] = probe_calls(probe, capture, n)
        if not (veto or fault):
            self.coverage(name, slots, Counter(job["counts"]))
            if name == "multihost":
                check_mixed(capture, n)
            if name == "floating":
                check(rows(out) == {(0, 0): [(5, "f0x4044000000000000"),
                                             (8, "f0x4041000000000000")]}, out)
            if name in ("decision", "subgroup"):
                check_decisions(name, capture, out)
            if name == "feedback":
                check(rows(out) == {(0, 0): [(9, 212)]}, out)
            expected = {
                "gradient-descent": ["f0x3fffffc000000000"],
                "matmul": ["f0x4064600000000000"],
                "tensor-contract": ["f0x4065800000000000", "f0x4068c00000000000"],
            }
            if name in expected:
                check([x for stream in rows(out).values() for _, x in stream] == expected[name], out)
            if name == "jacobi-f64":
                check(rows(out) == {(0, 0): [(6, "f0x4021000000000000")]}, out)
            if name == "llvm-worker":
                check(rows(out) == {(0, 0): [(0, 0), (4, 20)], (1, 1): [(0, 1)],
                                    (2, 2): [(0, 3)]}, out)
            if name == "profile":
                values = [(3, "f0x40a544ec3a9a7344"), (5, "f0x40b37d82b2245ead")]
                check(rows(out) == {(0, 0): values[:job["length"] // 256]}, out)
                header = json.loads(lines(capture, 0, "llvproto")[2])
                check(header["binding"]["value"] == job["length"], label)
            if name == "parameters":
                size, m, seed, enabled = job["binding"]
                check([value for _, value in rows(out)[0, 0]] == [size*seed*enabled, m*(m-1)//2], out)
                for r in range(n):
                    header = json.loads(lines(capture, r, "llvproto")[2])
                    check(header["version"] == 11 and header["binding"]["values"] == job["binding"], label)
            if name == "device-split":
                check([value for _, value in rows(out)[0, 0]] == [768, 1292], out)
            if name == "placed":
                expected = {(rank, pid): [(9, rank)] for pid, rank in enumerate([2, 2, 0, 2, 2])}
                expected[2, 0].insert(0, (5, 10))
                expected[2, 3].insert(0, (8, 60))
                check(rows(out) == expected, out)
                for r in range(n):
                    records = lines(capture, r, "llvproto")[3:-1]
                    roots = [int(s.split()[4]) for s in records if s.startswith("reduce ")]
                    check(roots == [2, 2], roots)
                _, mismatch = run(multi, success=False, env=BASE_ENV)
                check("different program image" in mismatch, mismatch)
            if name in ("split", "split-reverse"):
                check(rows(out) == {(1, 1): [(4, 8), (6, 14)], (0, 0): [(11, 94)]}, out)
            # Only these placements put the two shard owners on different hosts.
            if name in ("memory", "split", "split-reverse") and slots in ((1, 1), (1, 2)):
                revision = json.loads(lines(capture, 0, "llvproto")[2])["version"]
                check_short_windows(name, Counter(job["counts"]), revision,
                                    env.get("LLVOS_WINDOW_DISABLE"))
        print(f"{label}  {report.strip()}", flush=True)

    @staticmethod
    def coverage(name, slots, c):
        if len(slots) == 1:
            check(not any(c[k] for k in ("exchange", "get", "put", "messages", "partials")), c)
            if name in ("shared", "forced") and slots == (2,):
                check(c["mapped_load"] and c["mapped_store"], c)
            return
        if name == "multihost" and slots == (2, 1):
            check([c[key] for key in ("exchange", "messages", "partials", "get", "put",
                                      "mapped_load", "mapped_store", "root", "updates")]
                  == [4, 2, 7, 1, 1, 2, 2, 1, 12], c)
        if name == "shared":
            check(c["messages"] and c["map-free"] == sum(slots), c)
            if slots == (2, 1):
                check(c["mapped_load"] and c["mapped_store"], c)
        if name == "memory" and sum(slots) == 3:
            check(c["empty_arenas"] == 1, c)
        if name in ("decision", "subgroup"):
            # Ranks 0 and 1 are on the first kernel. Rank 3 decides on the second.
            receipts, syncs = (6, 12) if name == "decision" else (1, 2)
            check(c["flow-receive"] == c["flow-confirm"] == receipts, c)
            check(c["flow-sync"] == syncs, c)
        if name == "llvm-worker":
            check(c["messages"] == 1, c)
        if name in ("profile", "parameters", "device-split"):
            check(c["get"] + c["messages"] > 0, c)
        if name == "feedback":
            check(c["root"] == 2 and c["reduce"] == 4, c)
        if name in ("cotangent", "reversed", "shared-add"):
            check(c["partials"] and c["updates"] == 8, c)
        if name in ("protocol", "multihost", "ring"):
            check(c["exchange"] and c["request"] and c["root"] and
                  c["reduce"] == sum(slots) * c["root"], c)
        if name in ("floating", "fp-pairs"):
            # The example widens before summing. For the 31-PID probe, parity
            # placement separates both endpoints of all 30 pairs per precision.
            expected = {
                ("floating", (1, 1)): (4, 6, 0, 4),
                ("floating", (2, 1)): (2, 6, 0, 4),
                ("fp-pairs", (1, 1)): (60, 60, 15, 15),
                ("fp-pairs", (2, 1)): (40, 60, 30, 30),
            }[name, slots]
            check((c["exchange"], c["fp_add"], c["fp_send32"], c["fp_send64"]) == expected, c)
            check(not c["reduce"], c)
        if name == "chunked":
            check(c["put"] == 2 and c["messages"] == 2, c)
        if name == "gradient-descent":
            check(c["partials"] and c["updates"], c)
        if name in ("matmul", "tensor-contract"):
            check(c["slice-input"], c)
            if name == "tensor-contract":
                check(c["slice-output"], c)
        if name in ("grid", "grid-periodic"):
            # PID mod 2 separates every adjacent pair. At 2+1 only the
            # two open horizontal edges incident to column two cross hosts.
            sends = 20 if name == "grid-periodic" else (14 if slots == (1, 1) else 4)
            check(c["exchange"] == sends and c["root"] == 1 and c["reduce"] == sum(slots), c)
        if name == "placed":
            check(c["exchange"] == 4 and c["empty_arenas"] == 1 and c["root"] == 2, c)
        if name in ("multihost", "shared", "cotangent") and sum(slots) > 5:
            check(c["empty_arenas"] >= sum(slots) - 5, c)

    @staticmethod
    def schedule(suite):
        jobs = []

        def add(name, slots, probe=None, **options):
            key = name + (f"-{probe}-pmpi" if probe else "")
            jobs.append((key, name, slots, probe, options))

        for name in ("multihost", "shared", "memory", "cotangent", "protocol", "lifetime",
                     "epochs", "forced"):
            for slots in LAYOUTS:
                veto = "forced" if name == "forced" and len(slots) == 2 else None
                add(name, slots, veto=veto)
        add("shared", (1, 1), veto="budget")
        add("late", (1, 1), veto="late")
        for name in ("multihost", "memory"):
            add(name, (1, 2))
        for name in ("multihost", "shared", "cotangent"):
            add(name, (4, 3))
        add("protocol", (5, 3))
        for name in ("ring", "reduce", "hello", "stencil", "mixed", "reversed", "shared-add"):
            add(name, (2, 1))
        add("chunked", (1, 1))
        for slots in ((1, 1), (2, 1)):
            add("multihost", slots, "lifetime")
        for plain in (False, True):
            add("shared", (2, 1), "lifetime", plain=plain)
            add("shared", (1, 1), "lifetime", veto="budget", plain=plain)
        add("shared", (1, 1), "lifetime", fault="peer-thread")
        add("forced", (2, 1), "lifetime", veto="forced")
        for fault in (None, "put", "partials"):
            add("window-probe", (1, 2), "window", fault=fault)
        for fault in (None, "swap", "sum"):
            add("protocol-probe", (1, 1), "protocol", fault=fault)
        # A missing suite number identifies the original 62-job recordings.
        if suite >= 2:
            for slots in ((1, 1), (2, 1)):
                add("grid", slots)
            add("grid-periodic", (1, 1))
            add("placed", (2, 1), policy="moved")
            add("split", (1, 1))
            add("split", (1, 2), policy="fallback")
            add("split-reverse", (1, 1))
            # Both ranks on the first host can pass individual limits
            # while their simultaneous allocations exceed the host limit.
            for slots, peak in [((1, 1), 80), ((2, 1), 112)]:
                add("shared", slots, policy=f"limit{peak}")
                add("shared", slots, policy=f"limit{peak-1}", veto="host")
        if suite >= 3:
            for slots in ((1, 1), (2, 1)):
                add("floating", slots)
                add("fp-pairs", slots, "fp", policy="parity" if slots == (2, 1) else None)
        if suite >= 4:
            add("decision", (2, 2), policy="decision")
            add("subgroup", (2, 2))
            add("feedback", (1, 1))
            add("jacobi-f64", (1, 1))
            add("llvm-worker", (2, 1))
        if suite >= 5:
            for delivery in ("source", "bitcode", "missing", "corrupt"):
                jobs.append(("lli", "llvm-worker", (2, 1), None,
                             dict(delivery=delivery, veto="input" if delivery in ("missing", "corrupt") else None)))
            jobs.append(("from-bc", "llvm-worker", (2, 1), None, dict(delivery="deployed")))
        if suite >= 6:
            for key, delivery in [("profile-lli", "bitcode"), ("profile-deployed", "deployed")]:
                for length in (256, 512):
                    jobs.append((key, "profile", (2, 1), None, dict(delivery=delivery, length=length)))
        if suite >= 7:
            for suffix, delivery in (("lli", "bitcode"), ("deployed", "deployed")):
                jobs.append(("linked-" + suffix, "llvm-worker", (2, 1), None, dict(delivery=delivery)))
                for binding, state in (([5, 3, 7, 1], "miss"), ([5, 3, 7, 1], "hit"), ([1, 8, 23, 0], "miss")):
                    jobs.append(("parameters-" + suffix, "parameters", (2, 1), None,
                                 dict(delivery=delivery, binding=binding, cache=state)))
            for length in (513, 515):
                jobs.append(("device-split-lli", "device-split", (1, 1), None,
                             dict(delivery="bitcode", length=length)))
        if suite >= 8:
            for name in ("gradient-descent", "matmul", "tensor-contract"):
                add(name, (2, 1))
        return jobs

    def run(self):
        jobs = self.schedule(self.report.get("suite", 1))
        remaining = Counter(key for key, *_ in jobs)
        for key, name, slots, probe, options in jobs:
            self.job(key, name, slots, probe, **options)
            # Reuse the identical static executable across layouts, then
            # reclaim its two guest copies. Keep the hashes and all captures.
            remaining[key] -= 1
            if not self.replaying and remaining[key] == 0:
                for guest in self.guests:
                    execute(guest.name, "unlink", self.executable(key))
                    if key in JIT_KEYS:
                        execute(guest.name, "unlink", self.work / "llvos-run")
        failures = damaged(COMPILER, self.out, BASE_ENV)
        if self.replaying:
            check(self.checked == len(self.report["jobs"]), "unexpected jobs")
            check(failures.keys() == self.report["negative_controls"].keys(), "changed controls")
            print(f"Replayed {self.checked} MPI jobs from {self.out}")
            return
        self.report["negative_controls"] = failures
        self.report["complete"] = True
        self.save()
        print(f"Passed {len(self.report['jobs'])} MPI jobs. Results in {self.out}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="verify an existing run offline")
    parser.add_argument("--output", type=Path, default=ROOT / "build/multihost/runs")
    parser.add_argument("--name", default=time.strftime("run-%Y%m%d-%H%M%S"))
    parser.add_argument("--guests", nargs=2, default=["llvos-a", "llvos-b"])
    parser.add_argument("--timeout", type=int, default=60)
    options = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", options.name) or options.timeout < 1:
        parser.error("expected a simple unique run name and positive timeout")
    Campaign(options).run()
