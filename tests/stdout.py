#!/usr/bin/env python3
"""Reject lost output in the CLI and in a rank writing directly to stdout."""

from pathlib import Path
import sys
import tempfile

from launch import Campaign
from native import ROOT, check, run


def exercise(c):
    path, exe = c.build("hello", (ROOT / "examples/hello.llo").read_text())
    reference = [c.compiler, "--run-ref", path, 2]
    launch = [c.launcher, "-np", 2]
    expected, _ = run(reference, env=c.env)
    actual, _ = run([*launch, exe], env=c.settings())
    check(expected and sorted(expected.splitlines()) == sorted(actual.splitlines()), (expected, actual))

    # MPI can reuse a closed descriptor during startup. Keep an unwritable
    # descriptor open as well to exercise a failed write or flush directly.
    redirects = [">&-", "1</dev/null"]
    if sys.platform.startswith("linux"):
        check(Path("/dev/full").is_char_device(), "expected /dev/full")
        redirects.append(">/dev/full")
    for redirect in redirects:
        # Apply redirection inside each MPI process. A launcher forwarding
        # results through pipes can hide downstream failures from the ranks.
        shell = ["/bin/sh", "-c", f'exec "$@" {redirect}', "stdout-check"]
        for command in [reference, [c.compiler, "--check", path], [c.compiler, "--check", path, "--json"]]:
            out, err = run([*shell, *command], env=c.env, success=False, expected_exit=1)
            check(not out and "failed to write stdout" in err, (command, redirect, out, err))
        out, err = run([*launch, *shell, exe], env=c.settings(), success=False)
        check("LLVOS fatal:" in err and "stdout" in err, (redirect, out, err))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Campaign(Path(directory), Path(sys.argv[1]), Path(sys.argv[2])))
    print("Verified normal output and failure handling for CLI and MPI stdout")
