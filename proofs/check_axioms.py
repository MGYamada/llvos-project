#!/usr/bin/env python3
"""Check each #print axioms command against Lean's own report at that line."""

from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = Path(__file__).resolve().with_name("Audit.lean")


def declarations(source):
    expected = {}
    for line, text in enumerate(source.splitlines(), 1):
        command = text.partition("--")[0].strip()
        if command.startswith("#print"):
            match = re.fullmatch(r"#print\s+axioms\s+(\S+)", command)
            if not match:
                raise ValueError(f"line {line}: expected one #print axioms command")
            expected[line] = match[1]
    if not expected:
        raise ValueError("empty axiom audit")
    repeated = [name for name, n in Counter(expected.values()).items() if n > 1]
    if repeated:
        raise ValueError(f"duplicate declarations: {repeated}")
    return expected


def check_reports(expected, messages):
    pending = expected.copy()
    used = set()
    for raw in messages:
        msg = json.loads(raw)
        if msg["severity"] != "information" or Path(msg["fileName"]).name != AUDIT.name:
            raise ValueError(f"unexpected diagnostic: {msg['data']}")
        line = msg["pos"]["line"]
        name = pending.pop(line, None)
        if name is None:
            raise ValueError(f"line {line}: duplicate or unrequested report")
        match = re.fullmatch(
            rf"'{re.escape(name)}'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\[\]]+)\])",
            msg["data"].strip())
        if not match:
            raise ValueError(f"line {line}: expected {name}, received {msg['data']}")
        axioms = set() if match[1] is None else {x.strip() for x in match[1].split(",")}
        if axioms - ALLOWED:
            raise ValueError(f"{name}: unexpected axioms {sorted(axioms - ALLOWED)}")
        used.update(axioms)
    if pending:
        raise ValueError(f"missing reports: {list(pending.values())}")
    return used


def main():
    expected = declarations(AUDIT.read_text())
    result = subprocess.run(["lake", "env", "lean", "--json", "-DwarningAsError=true", AUDIT.name],
                            cwd=AUDIT.parent, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        sys.stderr.write(result.stdout)
        return result.returncode
    used = check_reports(expected, result.stdout.splitlines())
    print(f"Verified {len(expected)} axiom reports. Axioms used: {', '.join(sorted(used)) or 'none'}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, TypeError) as error:
        sys.exit(f"Audit failed: {error}")
