"""Cross-check private qualification artifacts against one clean source revision."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tarfile

from check_ctest import check_ctest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tests"))
from multihost import validate_schedule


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
    outcomes, ranks = Counter(), Counter()
    for job in report["jobs"]:
        spec = job["spec"]
        category = "rejected" if "error" in spec else spec["mode"]
        outcomes[category] += 1
        ranks[category] += sum(spec["slots"])
    hashes = {}
    guests = {g["name"] for g in report["guests"]}
    require(len(guests) == 2, "Expected two guests")
    for name, entry in report["binaries"].items():
        values = entry["sha256"]
        require(set(values) == guests and len(set(values.values())) == 1, "Unequal executables")
        hashes[name] = next(iter(values.values()))
    return dict(jobs=outcomes, ranks=ranks, binaries=hashes)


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
              "examples", ":!proofs"]
    tracked = subprocess.check_output(["git", "ls-files", "-z", "--", *inputs]).decode()
    files = compare_archive(setup / "project.tar.gz", {p: Path(p) for p in tracked.split("\0") if p})
    timing = json.loads((setup / "toolchain-timing.json").read_text())
    meta = timing["environment"]
    require(meta["revision"] == digest((setup / "project.tar.gz").read_bytes()) and
            meta["linking"] == "static" and meta["llvm"] == "23.1.7" and
            meta["ranks"] == 3 and meta["samples"] == 5 and
            meta["sha256"] == digest(Path("examples/llo1-step.llo").read_bytes()),
            "Wrong Linux benchmark inputs")
    require(set(timing["series"]) == {"llvm", "llvos_cli", "embedded_default", "source",
            "source_broadcast", "image_o0", "image_o2", "embedded_o2", "image_o2_cached"} and
            all("first" in series and len(series["repetitions"]) == meta["samples"]
                for series in timing["series"].values()), "Incomplete Linux measurements")
    report = json.loads((campaign / "report.json").read_text())
    validate_schedule(report)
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
    require("5.0.3" in report["hydra"], "Unexpected MPICH build")
    summary.update(revision=revision, suite=report["suite"], ctest=suites,
                   project_files=files, capture_files=entries,
                   capture_sha256=sha, mpi=report["hydra"].splitlines()[0],
                   mpi_sha256=report["lib/libmpi.so.12"], proxy_sha256=report["bin/hydra_pmi_proxy"],
                   llvos=report["llvos"], lean=report["lean"], llvm=report["llvm"],
                   environment=report["environment"], kernel=report["kernel"])
    print(json.dumps(summary, sort_keys=True, indent=2))


if __name__ == "__main__":
    verify(Path(sys.argv[1]), sys.argv[2])
