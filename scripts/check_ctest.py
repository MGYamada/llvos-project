"""Enforce the same complete test inventory on the host and in Linux guests."""

import sys
from xml.etree import ElementTree


REQUIRED = {"lean", "llo1", "llo1_ownership", "llo1_numeric", "llo1_reduce", "llo1_distribution", "llo1_source",
            "version", "llvm_input", "llvm_worker", "control", "native", "launch", "grid", "window_profile",
            "model_diagnostics", "model_scaling",
            "llvm_cli", "distributed_bitcode", "lli_distributed", "boot_args", "inspection", "installation",
            "link_workers", "device_plan", "targets", "parameters", "jit_cache", "policies",
            "shards", "stdout", "field_add", "floating", "life", "shard_ops", "stencil", "slices",
            "protocol_profile", "lifetime_profile", "protocol_progress"}


def check_ctest(path):
    passed = set()
    for case in ElementTree.parse(path).iter("testcase"):
        name = case.get("name")
        failed = any(case.find(tag) is not None for tag in ("skipped", "failure", "error"))
        if not name or case.get("status") != "run" or failed or name in passed:
            raise SystemExit(f"Skipped, failed or duplicate CTest suite: {name}")
        passed.add(name)
    if REQUIRED - passed:
        raise SystemExit(f"Missing CTest suites: {sorted(REQUIRED - passed)}")
    return len(passed)


if __name__ == "__main__":
    print(f"Validated {check_ctest(sys.argv[1])} CTest suites")
