"""Enforce the same complete test inventory on the host and in Linux guests."""

import sys
from xml.etree import ElementTree


required = {"lean", "version", "native", "launch", "grid", "window_profile",
            "protocol_profile", "lifetime_profile", "protocol_progress"}
passed = set()
for case in ElementTree.parse(sys.argv[1]).iter("testcase"):
    name = case.get("name")
    if (case.get("status") != "run" or any(case.find(tag) is not None
            for tag in ("skipped", "failure", "error")) or name in passed):
        raise SystemExit(f"Skipped, failed or duplicate CTest suite: {name}")
    passed.add(name)
if required - passed:
    raise SystemExit(f"Missing CTest suites: {sorted(required - passed)}")
print(f"Validated {len(passed)} CTest suites")
