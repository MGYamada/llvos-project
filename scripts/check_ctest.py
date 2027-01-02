"""Enforce the same complete test inventory on the host and in Linux guests."""

import sys
from xml.etree import ElementTree


REQUIRED = {
    "lean", "diagnostics", "scaling", "version", "installation", "llvm_input", "llvm_cli",
    "llo1", "llo1_ownership", "llo1_numeric", "llo1_reduce", "llo1_distribution", "llo1_source", "llo1_helpers",
    "llo1_codegen", "llo1_transfer", "llo1_intrinsics",
}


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
