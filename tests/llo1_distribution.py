"""Standalone/embedded parity, portable replay and JIT object reuse."""
import hashlib
import json
import os
import struct
import subprocess
import sys
import tempfile

from llo1 import ROOT, invoke
from llo1_runner import Runner


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_text())


def cache_test(t, executable):
    cache = t.work / "objects"
    env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    env.update(LLVOS_JIT_CACHE=str(cache), LLVOS_TIMING="1")

    def run(status, *args, option="-O2"):
        cmd = [t.mpi, "-n", "3", *args, "--llvos-arg=data=[10,20,30,40]", "--dump-arrays", option]
        r = subprocess.run(cmd, text=True, env=env, timeout=30, capture_output=True)
        assert r.returncode == 0 and r.stdout == "data=[40,30,20,10]\n", r
        for rank in range(3):
            assert f"rank={rank} status={status}" in r.stderr, r.stderr

    run("miss", t.runner, t.image)
    entries = list(cache.glob("*.llvos-obj"))
    assert len(entries) == 3
    # Exec preserves the writer PID. Leave a file under each exact name
    # used by the previous cache implementation, then require a warm hit.
    for file in entries:
        file.unlink()
    wrapper = t.work / "stale-cache"
    wrapper.write_text("#!/bin/sh\nset -eu\n" + "".join(
        f'echo stale >"$LLVOS_JIT_CACHE/{file.name}.tmp.$$"\n' for file in entries) +
        'exec "$@"\n')
    wrapper.chmod(0o700)
    run("miss", wrapper, t.runner, t.image)
    leftovers = list(cache.glob("*.tmp.*"))
    assert len(leftovers) == 9 and all(p.read_text() == "stale\n" for p in leftovers)
    run("hit", executable)
    for file in entries:
        file.write_bytes(b"incomplete")
    run("invalid", t.runner, t.image)
    run("hit", t.runner, t.image)
    run("miss", executable, option="-O0")
    assert len(list(cache.glob("*.llvos-obj"))) == 6
    # A preparation failure on a single idle rank must prevent execution.
    launch = [t.runner, t.image, "--llvos-arg=data=[1,2]", "--dump-arrays"]
    r = subprocess.run([t.mpi, "-n", "1", "env", "LLVOS_JIT_CACHE=relative", *launch,
                        ":", "-n", "2", *launch], text=True, env=env, timeout=30, capture_output=True)
    assert r.returncode != 0 and "requires an absolute directory" in r.stderr and not r.stdout.strip(), r


def test(t):
    mixed = (ROOT / "examples/llo1-reverse.llo").read_text()
    image = t.compile(mixed, "reverse")
    exe = t.work / "reverse program"
    trace = t.work / "record.json"
    alt = t.work / "replay.json"
    invoke(t.cli, "--embed-image", image, "-o", exe)
    for command in [[exe], [t.runner, image]]:
        invoke(t.mpi, "-n", 2, *command, "--llvos-arg", "data=1", error="--llvos-arg=NAME=VALUE")
    assert image.read_bytes() in exe.read_bytes()
    invoke(t.cli, "--embed-image", image, "-o", image, error="overwrite")
    invoke(t.cli, t.file, "-o", t.file, error="overwrite")
    cache_test(t, exe)
    bulk = "--llvos-arg=data=[10,20,30,40]"
    standalone = [t.mpi, "-n", 3, t.runner, image, "--dump-arrays"]
    embedded = [t.mpi, "-n", 3, exe, "--dump-arrays"]
    expected = "data=[40,30,20,10]"
    assert invoke(*standalone, bulk, f"--trace={trace}", placement="2,2,0") == expected
    saved = read(trace)
    assert [saved[k] for k in ["generation", "trace", "runtime", "image"]] == [1]*4
    assert saved["inputs"]["parameters"] == [
        {"access": 2, "name": "data", "type": 64, "length": 4,
         "sha256": sha256(struct.pack("<4Q", 10, 20, 30, 40))}]
    assert saved["arrays"][0]["sha256"] == sha256(struct.pack("<4Q", 40, 30, 20, 10))
    assert saved["inputs"]["placement"] == [2, 2, 0]
    assert saved["events"][-3:] == [["wait", 0], ["commit", 0, 0, 4], ["return", 0]]
    parts = [["data=0:[10]"], [], ["data=1:[20,30,40]"]]
    assert t.distributed(["data=4"], parts, options=[f"--replay={trace}"]) == expected
    assert invoke(*embedded, bulk, f"--replay={trace}", "-O0") == expected
    assert invoke(*embedded, bulk, f"--trace={alt}", placement="2,2,0") == expected
    assert saved == read(alt)
    assert t.distributed(["data=4"], parts, options=[f"--replay={alt}"]) == expected
    for key in ["image", "runtime", "generation", "trace"]:
        changed = {**saved, key: 19}
        alt.write_text(json.dumps(changed))
        if key in ("image", "runtime"):
            assert invoke(*standalone, bulk, f"--replay={alt}") == expected
        else:
            invoke(*embedded, bulk, f"--replay={alt}", error="unsupported LLO generation or Trace version")
    for altered in [{"events": saved["events"][:-1]}, {"arrays": []}, {"results": [4]}, {"error": "bad"}]:
        alt.write_text(json.dumps({**saved, **altered}))
        invoke(*standalone, bulk, f"--replay={alt}", error="Trace execution mismatch")
    for args in [["--llvos-arg=data=[10,20,30,41]"], [bulk, "--kernel-limit=8"]]:
        assert not invoke(*embedded, *args, f"--replay={trace}", error="before execution")
    invoke(*standalone, bulk, f"--replay={trace}", error="before execution", placement="0,1,2")
    invoke(*standalone, bulk, f"--trace={trace}", error="Trace output already exists")
    invoke(*standalone, bulk, f"--replay={trace}", f"--trace={alt}", error="specify either")
    invoke(*standalone, f"--replay={trace}", error="expected one argument data")
    # The identity excludes unrelated functions, source formatting and Image
    # packaging, but it includes the selected entry and actual computation.
    extra = """\ndefine i64 @unrelated(i64 %n) {
  %v = add i64 %n, 4
  ret i64 %v
}
"""
    same = t.compile(mixed + extra, "unrelated")
    assert same.read_bytes() == image.read_bytes()
    assert invoke(t.mpi, "-n", 3, t.runner, same, bulk, f"--replay={trace}", "--dump-arrays") == expected
    for edit in [mixed.replace("@run(", "@run2("), mixed.replace("load i64 %dst, %other", "load i64 %dst, %index")]:
        t.compile(edit, "changed")
        invoke(t.mpi, "-n", 3, t.runner, t.image, bulk, f"--replay={trace}", error="before execution")
    for key in ["generation", "image"]:
        broken = t.work / "broken.image"
        broken.write_text(image.read_text().replace(f'"{key}":1', f'"{key}":2'))
        invoke(t.cli, "--embed-image", broken, "-o", exe, error="unsupported LLO generation or Image version")
        invoke(t.mpi, "-n", 3, t.runner, broken, bulk, error="unsupported LLO generation or Image version")
    unknown = t.work / "unknown.image"
    unknown.write_text(image.read_text().replace('"sub"', '"badop"'))
    invoke(t.cli, "--embed-image", unknown, "-o", exe, error="unsupported computation")
    invoke(t.mpi, "-n", 3, t.runner, unknown, bulk, error="unsupported computation")

    # Failure records retain committed updates. Changing the selected wait
    # order must fail the input check, not replay a different sequence.
    bad = (ROOT / "examples/llo1-wait.llo").read_text()
    t.compile(bad, "fault")
    invoke(t.cli, t.file, "-o", exe)
    failure = t.work / "failure.json"
    args = ["--llvos-arg=a=[8]", "--llvos-arg=b=[12]", "--llvos-arg=first=1", "--dump-arrays"]
    assert invoke(t.mpi, "-n", 2, exe, *args, f"--trace={failure}", error="failed at wait") == "a=[16]\nb=[12]"
    assert invoke(t.mpi, "-n", 2, t.runner, t.image, *args, f"--replay={failure}",
                  error="failed at wait") == "a=[16]\nb=[12]"
    assert not invoke(t.mpi, "-n", 2, exe, *args[:2], "--llvos-arg=first=0", f"--replay={failure}",
                      error="before execution")
    assert read(failure)["events"][-3:-1] == [["wait", 1], ["failure", 1, 0, 1]]

    source = """llo 1
define kernel @overwrite(&[float] %ignore, &mut [float] %out) {
  ret float 1.0
}
define llo @run(&[float] %a, &mut [float] %b) system 2 {
  %t = launch @overwrite(%a, %b)
  wait %t
  ret void
}
"""
    t.compile(source, "float")
    values = t.work / "float.json"
    base = [t.mpi, "-n", 3, t.runner, t.image]
    invoke(*base, "--llvos-arg=a=[-0]", "--llvos-arg=b=[f0x7fc00123]", f"--trace={values}")
    ps = read(values)["inputs"]["parameters"]
    assert [x["sha256"] for x in ps] == [sha256(struct.pack("<I", v)) for v in (0x80000000, 0x7fc00123)]
    for a, b in [("0", "f0x7fc00123"), ("-0", "f0x7fc00124")]:
        invoke(*base, f"--llvos-arg=a=[{a}]", f"--llvos-arg=b=[{b}]", f"--replay={values}",
               error="before execution")
    empty = t.work / "empty.json"
    invoke(*base, "--llvos-arg=a=[]", "--llvos-arg=b=[]", f"--trace={empty}")
    assert all(p["sha256"] == sha256(b"") for p in read(empty)["inputs"]["parameters"])
    invoke(*base, "--llvos-arg=a=0", "--llvos-arg=b=0", f"--replay={empty}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        test(Runner(sys.argv, work))
    print("LLO 1 distribution, cache and Trace replay passed")
