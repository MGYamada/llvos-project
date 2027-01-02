#!/usr/bin/env python3
"""Run and replay LLO 1 qualification jobs across two isolated Linux guests."""

import argparse
from collections import Counter
from dataclasses import asdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import struct
import tempfile
import time

from apple_mpi import MPI, OFI, execute, identify, launch
from support import ROOT, check, run


COMPILER = ROOT / ".lake/build/bin/llvos"
PROJECT = Path("/opt/llvos")
TOOLS = PROJECT / "build/native/bin"
BASE_ENV = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
SUITE = "llo1"
INPUTS = {
    "step": [],
    "reverse": ["data=[1,2,3,4]"],
    "carry": ["n=3"],
    "gather": ["src=[11,22,33]", "indices=[2,0,9,1]", "dst=[0,0,0,0]", "guard=1"],
    "reduce": ["sum=[2,7,9]", "product=[3,5,8]"],
    "parts": ["x=[-8,0,7]", "d=3", "q=[0,0,0]", "r=[0,0,0]", "v=[0,0,0]"],
}
WAIT_ERROR = "kernel failed at wait: output index 0: load out of bounds"


def schedule():
    """The same program runs with and without a second host in both input modes."""
    jobs = []
    for name, bindings in INPUTS.items():
        for mode, slots in (("source", [1]), ("image", [2]), ("source", [1, 1]), ("image", [2, 1])):
            jobs.append(dict(name=name, slots=slots, mode=mode, bindings=bindings))
    for first in (0, 1):
        jobs.append(dict(name="wait", slots=[1, 1], mode="source", error=WAIT_ERROR,
                         bindings=["a=[8]", "b=[7]", f"first={first}"]))
    # The worker has neither a compiler nor the source tree. Per-rank reads must
    # fail before execution when only the leader has a copy.
    jobs.append(dict(name="step", slots=[1, 1], mode="per-rank", bindings=[],
                     error="cannot open .llo source"))
    common = dict(name="reverse", slots=[2, 1])
    jobs.append(dict(**common, mode="image", bindings=INPUTS["reverse"], trace="record",
                     placement="2,2,0", cache="miss"))
    jobs.append(dict(**common, mode="embedded", bindings=INPUTS["reverse"], trace="replay", cache="hit"))
    jobs.append(dict(**common, mode="embedded", bindings=["data=[1,2,3,5]"], trace="replay",
                     error="Trace input mismatch before execution"))
    return jobs


def example(name):
    return Path("examples") / f"llo1-{name}.llo"


def arguments(spec):
    return ["--dump-arrays", *("--llvos-arg=" + arg for arg in spec["bindings"])]


def check_trace(record):
    """Independent expectations for the traced reverse kernel, including bit order."""
    check(record["format"] == "llvos.trace" and
          all(record[k] == 1 for k in ("generation", "runtime", "image", "trace")), record)
    inputs = record["inputs"]
    check(inputs["ranks"] == inputs["processes"] == 3 and inputs["placement"] == [2, 2, 0], inputs)
    check(inputs["entry"] == "@run" and inputs["limit"] == 1000000 and
          re.fullmatch("[0-9a-f]{64}", inputs["program"]), inputs)
    before = sha256(struct.pack("<4Q", 1, 2, 3, 4)).hexdigest()
    after = sha256(struct.pack("<4Q", 4, 3, 2, 1)).hexdigest()
    check(inputs["parameters"] == [dict(name="data", type=64, access=2, length=4, sha256=before)], inputs)
    check(record["arrays"] == [dict(name="data", sha256=after)] and not record["error"]
          and record["results"] == [], record)
    check(record["events"] == [["block", 0], ["launch", 0, 0], ["borrow", 0, 0, 0, 4, 2],
                               ["wait", 0], ["commit", 0, 0, 4], ["return", 0]], record)


def validate_schedule(report):
    check(report.get("complete") and report.get("suite") == SUITE, "incomplete or unknown VM suite")
    check([job["spec"] for job in report["jobs"]] == schedule(), "unexpected VM schedule")
    names = {job["name"] for job in schedule()}
    check(set(report["sources"]) == names, "missing VM input")
    needed = {"llvos-lli", "llvos-run", "llvos-image", "reverse"} | {f"{n}.image" for n in INPUTS}
    check(set(report["binaries"]) == needed, "incomplete VM deployment")
    guests = report["guests"]
    for key in ("name", "ip", "boot", "hostname"):
        check(len(guests) == len({g[key] for g in guests}) == 2, f"expected separate guests by {key}")
    for entry in report["binaries"].values():
        hashes = entry["sha256"]
        check(set(hashes) == {g["name"] for g in guests} and len(set(hashes.values())) == 1,
              "inconsistent deployment between guests")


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


def digest(guest, path):
    return execute(guest.name, "sha256sum", path).split()[0]


class Campaign:
    def __init__(self, args):
        self.replaying = args.replay is not None
        if self.replaying:
            self.out = args.replay.resolve()
            self.report = json.loads((self.out / "report.json").read_text())
            self.limit = self.report["timeout_seconds"]
            return
        self.out = args.output.resolve() / args.name
        self.out.mkdir(mode=0o700, parents=True)
        self.work = Path("/tmp") / ("llvos-" + args.name)
        self.limit = args.timeout
        self.guests = [identify(name) for name in args.guests]
        for key in ("ip", "boot", "hostname"):
            check(len({getattr(g, key) for g in self.guests}) == 2, f"same {key}")
        self.leader = self.guests[0].name
        self.report = dict(suite=SUITE, guests=list(map(asdict, self.guests)), environment=OFI,
                           timeout_seconds=self.limit, binaries={}, jobs=[])
        for guest in self.guests:
            execute(guest.name, "mkdir", "-m", "700", self.work)
        for path in ("lib/libmpi.so.12", "bin/hydra_pmi_proxy"):
            hashes = {digest(g, MPI / path) for g in self.guests}
            check(len(hashes) == 1, (path, hashes))
            self.report[path] = hashes.pop()
        self.report["hydra"] = execute(self.leader, MPI / "bin/mpiexec", "-version")
        self.report["kernel"] = [execute(g.name, "uname", "-rm") for g in self.guests]
        self.report["lean"] = execute(self.leader, "/opt/lean/bin/lean", "--version")
        self.report["llvm"] = execute(self.leader, "/opt/llvm/bin/llvm-config", "--version")
        self.report["llvos"] = execute(self.leader, TOOLS / "llvos", "--version")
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
            mode = "600" if binary.suffix in (".image", ".json") else "700"
            execute(self.guests[1].name, "chmod", mode, binary)
        hashes = {g.name: digest(g, binary) for g in self.guests}
        check(len(set(hashes.values())) == 1, hashes)
        return hashes

    def deploy(self):
        # Both guests receive the runners, the Images and one embedded binary.
        # Only the leader receives sources. Do not rely on a shared filesystem.
        def stage(name, source=None):
            target = self.work / name
            if source:
                execute(self.leader, "cp", source, target)
            self.report["binaries"][name] = {"sha256": self.transfer(target)}

        stage("llvos-lli", TOOLS / "llvos-driver")  # The driver selects the command by argv[0].
        for name in ("llvos-run", "llvos-image"):
            stage(name, TOOLS / name)
        self.report["sources"] = {}
        for name in sorted({spec["name"] for spec in schedule()}):
            src = example(name)
            execute(self.guests[1].name, "test", "!", "-e", PROJECT / src)
            identity = digest(self.guests[0], PROJECT / src)
            check(identity == sha256((ROOT / src).read_bytes()).hexdigest(), src)
            self.report["sources"][name] = identity
            if name in INPUTS:
                path = self.work / f"{name}.image"
                execute(self.leader, TOOLS / "llvos", "--emit-image", PROJECT / src, "-o", path)
                stage(path.name)
        execute(self.leader, TOOLS / "llvos", "--embed-image", self.work / "reverse.image",
                "-o", self.work / "reverse", limit=self.limit)
        stage("reverse")
        self.save()

    def dispatch(self, spec):
        name = spec["name"]
        mode = spec["mode"]
        args = arguments(spec)
        env = {}
        if mode in ("source", "per-rank"):
            executable = self.work / "llvos-lli"
            flag = "--llvos-broadcast" if mode == "source" else "--llvos-per-rank"
            args = [flag, PROJECT / example(name), *args]
        elif mode == "image":
            executable = self.work / "llvos-image"
            args.insert(0, self.work / f"{name}.image")
        else:
            executable = self.work / name
        if "placement" in spec:
            env["LLVOS_PLACEMENT"] = spec["placement"]
        if "cache" in spec:
            env.update(LLVOS_JIT_CACHE=str(self.work / "objects"), LLVOS_TIMING="1")
        trace = self.work / "reverse.json"
        if "trace" in spec:
            args.append(("--trace=" if spec["trace"] == "record" else "--replay=") + str(trace))
        codes, out, err = launch(self.guests, spec["slots"], executable, env, self.work, self.limit, args)
        if spec.get("trace") == "record":
            hashes = self.transfer(trace)
            dest = self.out / trace.name
            run(["container", "cp", f"{self.leader}:{trace}", dest], limit=self.limit)
            dest.chmod(0o600)
            check(sha256(dest.read_bytes()).hexdigest() == hashes[self.leader], "Trace transfer failed")
        return dict(spec=spec, codes=codes, stdout=out, stderr=err)

    def verify(self, job):
        spec = job["spec"]
        error = spec.get("error")
        src = example(spec["name"])
        check(self.report["sources"][spec["name"]] == sha256((ROOT / src).read_bytes()).hexdigest(), src)
        status = 0 if not error else 2 if error == WAIT_ERROR else 1
        check(job["codes"] == [status] + [0] * len(spec["slots"]), job)
        count = sum(spec["slots"])
        if "cache" in spec:
            check_cache(job["stderr"], count, spec["cache"])
        elif error:
            check(error in job["stderr"], job)
        else:
            check(not job["stderr"], job)
        if status == 1:
            check(not job["stdout"], job)
            return
        out, err = run([COMPILER, "--run-ref", src, count, *arguments(spec)], env=BASE_ENV,
                       success=not error, expected_exit=int(bool(error)), limit=self.limit)
        check(job["stdout"] == out and (error in err if error else not err), (job, out, err))
        if spec.get("trace") == "record":
            check_trace(json.loads((self.out / "reverse.json").read_text()))

    def run(self):
        if self.replaying:
            validate_schedule(self.report)
            for job in self.report["jobs"]:
                self.verify(job)
            print(f"Replayed {len(self.report['jobs'])} LLO 1 jobs from {self.out}")
            return
        self.deploy()
        for spec in schedule():
            job = self.dispatch(spec)
            self.report["jobs"].append(job)
            self.save()
            self.verify(job)
        self.report["complete"] = True
        validate_schedule(self.report)
        self.save()
        print(f"Passed {len(self.report['jobs'])} LLO 1 jobs. Results in {self.out}")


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
