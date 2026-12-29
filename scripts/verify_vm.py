"""Cross-check private qualification artifacts against one clean source revision."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tarfile

from check_ctest import check_ctest


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def compare_archive(path, expected, private=False):
    """Require exactly the requested files and compare every byte without extraction."""
    pending = dict(expected)
    with tarfile.open(path) as archive:
        for member in archive:
            if private:
                require(not member.mode & 0o077, f"Non-private entry in {path.name}")
            if member.isdir():
                continue
            require(member.isfile() and member.name in pending, f"Unexpected entry in {path.name}")
            content = pending.pop(member.name).read_bytes()
            require(archive.extractfile(member).read() == content, f"Content differs in {path.name}")
    require(not pending, f"Incomplete archive {path.name}")
    return len(expected)


def summarize(report):
    outcomes, ranks, traffic = Counter(), Counter(), Counter()
    for job in report["jobs"]:
        if job["plain"]:
            category = "untraced"
        elif job["fault"]:
            category = "injected"
        elif len(job["slots"]) == 1:
            category = "single_host"
        elif job["veto"]:
            category = "veto"
        else:
            category = "accepted"
            traffic.update(job["counts"])
        outcomes[category] += 1
        ranks[category] += sum(job["slots"])
    hashes = {}
    guests = {g["name"] for g in report["guests"]}
    require(len(guests) == 2, "Expected two guests")
    for name, entry in report["binaries"].items():
        values = entry["sha256"]
        require(set(values) == guests and len(set(values.values())) == 1, "Unequal executables")
        hashes[name] = next(iter(values.values()))
    return dict(jobs=outcomes, ranks=ranks, accepted_counts=traffic,
                offline_controls=len(report["negative_controls"]), binaries=hashes)


def verify(root, name):
    record = root / "records" / name
    setup = root / "builds" / name
    campaign = root / "runs" / name
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    require(not subprocess.check_output(["git", "status", "--porcelain"]),
            "Use a clean checkout of the tested revision")
    require(name.startswith(revision + "-") and
            (record / "revision.txt").read_text().strip() == f"vm {revision}", "Wrong VM revision")
    for folder in (record, setup, campaign):
        for path in [folder, *folder.rglob("*")]:
            require(not path.is_symlink() and not path.stat().st_mode & 0o077,
                    f"Expected private files under {folder.name}")

    suites = check_ctest(setup / "ctest.xml")
    # Check the source sent to the builder and the runtime sent to the worker.
    inputs = ["CMakeLists.txt", "LICENSE", "NOTICE", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
              "*.lean", "FinSystem", "CoTangent", "LLVOS", "scripts", "native", "tests",
              "examples", "concept", ":!proofs"]
    tracked = subprocess.check_output(["git", "ls-files", "-z", "--", *inputs]).decode()
    files = compare_archive(setup / "project.tar.gz", {p: Path(p) for p in tracked.split("\0") if p})
    timing = json.loads((setup / "toolchain-timing.json").read_text())
    meta = timing["environment"]
    require(meta["revision"] == digest((setup / "project.tar.gz").read_bytes()) and
            meta["linking"] == "static" and meta["llvm"] == "23.1.7" and
            meta["ranks"] == 3 and meta["samples"] == 5 and
            meta["sha256"] == digest(Path("examples/llvm-worker.llo").read_bytes()),
            "Wrong Linux benchmark inputs")
    require(set(timing["series"]) == {"llvm", "llvos_cli", "embedded_default", "source",
            "source_broadcast", "bc_o2", "bc_o2_broadcast", "embedded_o2", "bc_o2_cached"} and
            all("first" in series and len(series["repetitions"]) == meta["samples"]
                for series in timing["series"].values()), "Incomplete Linux measurements")
    report = json.loads((campaign / "report.json").read_text())
    require(report["complete"] and report.get("suite") == 8 and len(report["jobs"]) == 104,
            "Expected all 104 jobs from VM suite 8")
    require([job.get("delivery") for job in report["jobs"][82:87]] ==
            ["source", "bitcode", "missing", "corrupt", "deployed"], "Missing distributed toolchain jobs")
    require([(job["binary"], job.get("length")) for job in report["jobs"][87:91]] ==
            [(key, n) for key in ("profile-lli", "profile-deployed") for n in (256, 512)],
            "Missing parameterized boot jobs")
    for offset, suffix in [(91, "lli"), (95, "deployed")]:
        linked, *runs = report["jobs"][offset:offset+4]
        require(linked["binary"] == "linked-" + suffix and
                [(job["binary"], job.get("cache"), job.get("binding")) for job in runs] == [
                    ("parameters-" + suffix, state, values) for state, values in
                    (("miss", [5, 3, 7, 1]), ("hit", [5, 3, 7, 1]), ("miss", [1, 8, 23, 0]))],
                "Missing separate linking or typed argument cache jobs")
    require([(job["binary"], job.get("length")) for job in report["jobs"][99:101]] ==
            [("device-split-lli", n) for n in (513, 515)], "Missing moving boundary CPU jobs")
    require([job["binary"] for job in report["jobs"][101:]] ==
            ["gradient-descent", "matmul", "tensor-contract"], "Missing distributed numerical jobs")
    with tarfile.open(setup / "mpi.tar.gz") as bundle:
        for path in ("lib/libmpi.so.12", "bin/hydra_pmi_proxy"):
            require(digest(bundle.extractfile(path).read()) == report[path], f"Wrong {path}")

    capture = record / "capture.tar.gz"
    sha = digest(capture.read_bytes())
    require((record / "capture.tar.gz.sha256").read_text().split() == [sha, capture.name],
            "Wrong capture checksum")
    captured = {str(p.relative_to(campaign.parent)): p for p in campaign.rglob("*") if p.is_file()}
    entries = compare_archive(capture, captured, private=True)
    summary = summarize(report)
    summary["median_ms"] = {label: series["median_ms"] for label, series in timing["series"].items()}
    versions = {job["mpi"] for job in report["jobs"] if not job["plain"] and job["veto"] != "input"}
    require(len(versions) == 1, "Expected one MPI implementation across all traced jobs")
    summary.update(revision=revision, suite=report["suite"], ctest=suites,
                   project_files=files, capture_files=entries,
                   capture_sha256=sha, mpi=versions.pop(),
                   mpi_sha256=report["lib/libmpi.so.12"], proxy_sha256=report["bin/hydra_pmi_proxy"],
                   llvos=report["llvos"], lean=report["lean"], llvm=report["llvm"],
                   environment=report["environment"], kernel=report["kernel"])
    print(json.dumps(summary, sort_keys=True, indent=2))


if __name__ == "__main__":
    verify(Path(sys.argv[1]), sys.argv[2])
