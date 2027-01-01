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
    source = ROOT / "examples/mixed.llo"
    _, _, fixture = c.launch(c.build("mixed", source.read_text()), 2)
    # A dash-prefixed filename can still be passed explicitly as a path.
    (c.root / "-hello.llo").write_text(path.read_text())
    run([c.compiler, "./-hello.llo"], cwd=c.root, env=c.env)
    check((c.root / "a.out").is_file(), "missing default linked output")
    commands = [reference, [c.compiler, "--check", path], [c.compiler, "--check", path, "--json"],
                [c.compiler, "--version"], [c.compiler, "--help"]]
    commands.extend([c.compiler, "--emit-" + kind, source, 2, 0]
                    for kind in ("llvm", "protocol", "windows"))
    commands.extend([c.compiler, flag, source, 2, fixture] for flag in
                    ("--check-protocol-trace", "--check-window-trace", "--check-lifetime-trace",
                     "--check-traces"))
    commands.append([c.compiler, "--check-traces", source, 2, fixture, "--lifetime"])
    for i, redirect in enumerate(redirects):
        # Apply redirection inside each MPI process. A launcher forwarding
        # results through pipes can hide downstream failures from the ranks.
        shell = ["/bin/sh", "-c", f'exec "$@" {redirect}', "stdout-check"]
        for command in commands:
            out, err = run([*shell, *command], env=c.env, success=False, expected_exit=1)
            check(not out and "failed to write stdout" in err, (command, redirect, out, err))
        # MPI_Abort may kill the launcher before it forwards stderr. Each
        # local rank opens a distinct file before exec, even without PMI_RANK.
        logs = c.root / f"stderr-{i}"
        logs.mkdir()
        shell = ["/bin/sh", "-c", f'exec "$@" 2>"$LOG_DIR/$$" {redirect}', "stdout-check"]
        out, err = run([*launch, *shell, exe], env=c.settings(LOG_DIR=str(logs)), success=False)
        messages = [line for log in logs.iterdir() for line in log.read_text().splitlines()]
        check(any("LLVOS fatal:" in line and "stdout" in line for line in messages),
              (redirect, out, err, messages))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Campaign(Path(directory), Path(sys.argv[1]), Path(sys.argv[2])))
    print("Verified normal output and failure handling for CLI and MPI stdout")
