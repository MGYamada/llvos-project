"""Exercise the public commands after moving an installation away from its build tree."""

import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

from native import ROOT, check, rows, run
import sdk_clients


def main(cmake, build, llvm, mpi):
    clean = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_") and k != "LLVM_CONFIG"}
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        staged = root / "original"
        prefix = root / "relocated sdk"
        lib = prefix / "lib/llvos"
        tools = prefix / "bin"
        cwd = root / "outside"
        cwd.mkdir()
        clean["PATH"] = os.pathsep.join(map(str, [tools, mpi.parent, "/usr/bin", "/bin"]))

        def invoke(*args, **options):
            return run(args, cwd=cwd, env=options.pop("env", clean), **options)

        def check_license():
            for name in ("LICENSE", "NOTICE"):
                installed = prefix / "share/licenses/llvos" / name
                check(installed.read_bytes() == (ROOT / name).read_bytes(), installed)

        def doctor(profile=None, *, failure=None, env=clean):
            args = ["--profile", profile] if profile else []
            out, err = invoke("llvos", "doctor", *args, "--json", env=env,
                              success=failure is None, expected_exit=0 if failure is None else 1)
            doc = json.loads(out)
            check(not err and doc["version"] == 1 and doc["profile"] == (profile or "sdk"), (doc, err))
            errors = [row for row in doc["checks"] if row["status"] != "ok"]
            check(doc["status"] == ("error" if errors else "ok"), doc)
            check(all(row["fix"] and row["path"] for row in errors), errors)
            if failure:
                check(any(row["name"] == failure for row in errors), errors)
            else:
                check(not errors, errors)
            return {row["name"]: row for row in doc["checks"]}

        cmd = [cmake, "--install", build, "--prefix"]
        invoke(*cmd, staged)
        staged.rename(prefix)
        check_license()
        for standard, public in [("llvm-as", "llvos-as"), ("llvm-dis", "llvos-dis"),
                                 ("opt", "llvos-opt"), ("lli", "llvos-lli")]:
            check(not os.path.lexists(tools / standard), standard)
            check(shutil.which(standard, path=f"{tools}:{llvm}") == str(llvm / standard), standard)
            check((prefix / "compat/bin" / standard).samefile(tools / public), standard)
        for path in prefix.rglob("*"):
            if path.is_symlink():
                check(not os.path.isabs(os.readlink(path)) and path.resolve().is_relative_to(prefix), path)
        config = (lib / "llvos.link").read_text()
        check(str(build) not in config and str(ROOT / ".lake") not in config and
              str(staged) not in config and str(prefix) not in config, config[:500])
        report = doctor()
        text, _ = invoke("llvos", "doctor", "--help")
        check("--profile" in text and "application" in text, text)
        invoke("llvos", "doctor", "--profile", "unknown", success=False, expected_exit=1)
        check(report["adapter"]["detail"] == "ABI 12" and report["LLVM library"]["detail"] == "23.1.7"
              and report["MPI library"]["detail"].startswith("MPI 5.0"), report)
        check(all(Path(report[name]["path"]).is_relative_to(prefix)
                  for name in ("llvos", "llvos-lli", "llvos-as", "llvos-link", "llvos-tool", "libllvos_runtime.a")), report)
        sdk_clients.exercise(cmake, cwd, prefix, llvm, mpi, clean, invoke)
        # The compiler, standalone runner and embedding config must work
        # after the installation has moved, including paths with spaces.
        step = prefix / "share/llvos/examples/llo1-step.llo"
        image, embedded = cwd / "step.image", cwd / "step program"
        invoke("llvos", "--emit-image", step, "-o", image)
        invoke("llvos", "--embed-image", image, "-o", embedded)
        for program in [[tools / "llvos-image", image], [embedded]]:
            out, _ = invoke(mpi, "-n", 3, *program)
            check(out == "4\n", out)
        text, err = invoke("llvos", "doctor", "--profile", "runtime")
        check(not err and "runtime  ok" in text and "5.0" in text, text)
        doctor("source")
        doctor("application")

        # Exercise both LLVM banners on each platform. The argument to
        # llvm-config is also a separate reader selection from the driver.
        override = cwd / "other tools"
        override.mkdir()
        config_tool = override / "llvm-config"
        config_tool.write_text("#!/bin/sh\nprintf '23.1.7\\n%s\\n' \"${0%/*}\"\n")
        config_tool.chmod(0o700)
        source_env = dict(clean, LLVM_CONFIG=str(config_tool))
        for name, banner in [("llvm-as", "Homebrew LLVM version 23.1.7"),
                             ("llvm-dis", "LLVM (http://llvm.org/):\\n  LLVM version 23.1.7")]:
            path = override / name
            path.write_text(f"#!/bin/sh\nprintf '{banner}\\n'\n")
            path.chmod(0o700)
        checks = doctor("source", env=source_env)
        check(checks["llvm-dis"]["detail"] == "LLVM version 23.1.7", checks)
        (override / "llvm-dis").write_text("#!/bin/sh\nprintf 'LLVM version 23.1.70\\n'\n")
        doctor("source", env=source_env, failure="llvm-dis")

        src = prefix / "share/llvos/examples/profile.llo"
        ir, marker, entry = src.read_text().partition("define llo")
        (cwd / "entry.llo").write_text(marker + entry)
        (cwd / "worker.ll").write_text(ir)
        invoke("llvos-link", "entry.llo", "worker.ll", "-o", "linked.bc")
        invoke("llvos", "--check", "linked.bc", "--llvos-arg=N=256")
        flag = "--llvos-arg=N=512"
        bc, fast, exe = (cwd / file for file in ("input.bc", "fast.bc", "app"))
        invoke("llvos-as", src, "-o", bc)
        invoke("llvos-opt", "-O2", bc, "-o", fast)
        ir, _ = invoke("llvos-dis", fast, "-o", "-")
        check("LLVOS|1|T|2|" in ir, ir[:200])
        invoke("llvos", "--check", fast, flag)
        ref, _ = invoke("llvos", "--run-ref", fast, 3, flag)
        check([v for _, v in rows(ref)[0, 0]] == ["f0x40a544ec3a9a7344", "f0x40b37d82b2245ead"], ref)
        launch = [mpi, "-n", 3]
        capture = root / "dump"
        capture.mkdir()
        out, _ = invoke(*launch, "llvos-lli", "--llvos-broadcast", flag, fast,
                        env=dict(clean, LLVOS_JIT_DUMP=str(capture)))
        check(rows(out) == rows(ref), out)
        report, _ = invoke("llvos", "--inspect", fast, 3, 1, "--jit-dump", capture, flag, "--json")
        check(json.loads(report)["observation"]["policy"] == "O2", report)
        invoke("llvos", fast, "-o", exe, limit=90)
        # Ordinary LLVM still uses the configured tools, including llc for linking.
        ordinary = cwd / "ordinary.ll"
        ordinary.write_text("define i32 @main() { ret i32 7 }\n")
        invoke("llvos", ordinary, "-o", cwd / "host")
        invoke(cwd / "host", success=False, expected_exit=7)

        # A missing local archive must not silently fall back to the build.
        archive = lib / "libllvos_runtime.a"
        archive.rename(cwd / archive.name)
        doctor(failure=archive.name)
        invoke("llvos", bc, "-o", cwd / "missing", success=False)
        check(not (cwd / "missing").exists(), "linked despite missing runtime archive")
        archive.write_bytes(b"this is not an archive")
        doctor(failure=archive.name)
        (cwd / archive.name).rename(archive)
        tool = lib / "bin/llvos-tool"
        tool.rename(cwd / tool.name)
        doctor("runtime", failure="llvos-tool")
        doctor("application")
        invoke("llvos", "--check", fast, success=False)
        (cwd / tool.name).rename(tool)
        frontend = lib / "bin/llvos-cli"
        frontend.rename(cwd / frontend.name)
        invoke("llvos", "--version", success=False)
        (cwd / frontend.name).rename(frontend)
        run_tool = lib / "bin/llvos-run"
        run_tool.rename(cwd / run_tool.name)
        doctor("application", failure="llvos-run")
        run_tool.write_text("#!/bin/sh\nprintf '9\\n22.0.0\\nold-llvm\\n4.1\\nold-mpi\\nold-mpi-version\\n'\n")
        run_tool.chmod(0o700)
        versions = doctor("application", failure="adapter")
        check({k for k, v in versions.items() if v["status"] == "error"} ==
              {"adapter", "LLVM library", "MPI library"}, versions)
        (cwd / run_tool.name).rename(run_tool)
        # The application can run even while the entire SDK is absent.
        prefix.rename(staged)
        out, _ = invoke(*launch, exe, flag)
        check(rows(out) == rows(ref), out)
        print("Relocated SDK, LLVM aliases, rank dumps, independent application and diagnostics passed", flush=True)

        invoke(*cmd, prefix, "--component", "Runtime")
        check_license()
        check(not (tools / "llvos-as").exists() and not (lib / "llvos.link").exists(), prefix)
        missing = dict(clean, LLVM_CONFIG=str(cwd / "no-llvm"))
        doctor("runtime", env=missing)
        doctor("source", failure="source reader", env=missing)
        doctor(failure="link configuration")
        out, _ = invoke(*launch, "llvos-lli", "--llvos-per-rank", flag, fast, env=missing)
        check(rows(out) == rows(ref), out)
        print("Runtime-only install accepts bitcode without external LLVM tools or SDK", flush=True)


if __name__ == "__main__":
    main(*(Path(p).absolute() for p in sys.argv[1:]))
