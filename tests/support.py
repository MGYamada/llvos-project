"""Shared assertions and bounded subprocesses for toolchain tests."""

import os
from pathlib import Path
import signal
import subprocess


ROOT = Path(__file__).resolve().parents[1]


def run(args, *, cwd=ROOT, env=None, success=True, limit=45, expected_exit=None):
    proc = subprocess.Popen(
        list(map(str, args)), cwd=cwd, env=env, start_new_session=True,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    try:
        out, err = proc.communicate(timeout=limit)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        raise RuntimeError(f"timeout in {args}\n{out}\n{err}") from None
    if (proc.returncode == 0) != success or (
            expected_exit is not None and proc.returncode != expected_exit):
        raise RuntimeError(f"exit {proc.returncode} in {args}\n{out}\n{err}")
    return out, err


def check(condition, why):
    if not condition:
        raise AssertionError(why)
