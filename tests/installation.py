"""Exercise the public commands after moving an installation away from its build tree."""

import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

from support import ROOT, check, run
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
        version = report["LLVM library"]["detail"]
        check(report["MPI library"]["detail"].startswith("MPI 5.0") and
              report["llvm-config"]["detail"] == version, report)
        # Exercise implementation detection independently of the host MPI.
        # The wrapper rejects any attempt to run an actual job.
        cfg = lib / "llvos.llvm"
        original = cfg.read_text()
        probe = lib / "bin/llvos-run"
        lines = invoke(probe, "--llvos-probe")[0].splitlines()
        check(report["LLO versions"]["detail"].endswith("= " + lines[0]), report)
        launcher = cwd / "site launcher"
        cfg.write_text(original.replace(original.splitlines()[2] + "\n", str(launcher) + "\n"))
        probe.rename(cwd / "real-runner")
        try:
            for library, banner, match in [
                ("MPICH Version: 5.0.3", "HYDRA build details:", "matches"),
                ("MPICH Version: 5.0.3", "mpiexec (Open MPI) 5.0.7", "does not match"),
                ("Open MPI v5.0.7", "mpiexec (OpenRTE) 4.1.0", "matches"),
                ("Open MPI v5.0.7", "HYDRA build details:", "does not match"),
                ("MPICH Version: 5.0.3", "site launcher", "unverified"),
                ("unknown MPI", "HYDRA build details:", "unverified"),
            ]:
                probe.write_text('#!/bin/sh\n[ "$*" = --llvos-probe ] || exit 2\n' +
                                 "cat <<'DATA'\n" + "\n".join(lines[:-1] + [library]) + "\nDATA\n")
                probe.chmod(0o700)
                launcher.write_text(f'#!/bin/sh\n[ "$*" = --version ] || exit 2\necho "{banner}"\n')
                launcher.chmod(0o700)
                failure = "mpiexec" if match == "does not match" else None
                item = doctor("sdk", failure=failure)["mpiexec"]
                check(match in item["detail"] and (not failure or "MPIEXEC_EXECUTABLE" in item["fix"]), item)
        finally:
            cfg.write_text(original)
            (cwd / "real-runner").replace(probe)
        check(all(Path(report[name]["path"]).is_relative_to(prefix)
                  for name in ("llvos", "llvos-lli", "llvos-as", "llvos-link", "llvos-import", "llvos-image", "libllo1_cpu.a")), report)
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
            for extra in ["input.dat", "--verbose"]:
                _, err = invoke(mpi, "-n", 2, *program, extra, success=False)
                check(extra in err and "--llvos-arg" not in err, err)
        text, err = invoke("llvos", "doctor", "--profile", "runtime")
        check(not err and "runtime  ok" in text and "5.0" in text, text)
        doctor("source")
        doctor("application")

        # Exercise both LLVM banners on each platform. The argument to
        # llvm-config is also a separate reader selection from the driver.
        override = cwd / "other tools"
        override.mkdir()
        config_tool = override / "llvm-config"
        config_tool.write_text("#!/bin/sh\nprintf '" + version + "\\n%s\\n' \"${0%/*}\"\n")
        config_tool.chmod(0o700)
        source_env = dict(clean, LLVM_CONFIG=str(config_tool))
        for name, banner in [("llvm-as", f"Homebrew LLVM version {version}"),
                             ("llvm-dis", f"LLVM (http://llvm.org/):\\n  LLVM version {version}")]:
            path = override / name
            path.write_text(f"#!/bin/sh\nprintf '{banner}\\n'\n")
            path.chmod(0o700)
        checks = doctor("source", env=source_env)
        check(checks["llvm-dis"]["detail"] == f"LLVM version {version}", checks)
        (override / "llvm-dis").write_text(f"#!/bin/sh\nprintf 'LLVM version {version}0\\n'\n")
        doctor("source", env=source_env, failure="llvm-dis")

        check({p.name for p in lib.glob("*.a")} == {"libllo1_cpu.a", "libllvos_LLVOS.a"}, lib)
        check(not (lib / "bin/llvos-tool").exists(), lib)
        for example in step.parent.glob("*.llo"):
            check(example.read_text().startswith("llo 1\n"), example)
            invoke("llvos", "--check", example)
        src = cwd / "entry.llo"
        src.write_text(step.read_text().replace("add i64 %index, 1", "call i64 @twice(i64 %index)"))
        helper = cwd / "helper.ll"
        helper.write_text("define i64 @twice(i64 %x) {\n  %v = mul i64 %x, 2\n  ret i64 %v\n}\n")
        bc, job, exe = (cwd / file for file in ("helper.bc", "linked.image", "app"))
        invoke("llvos-as", helper, "-o", bc)
        invoke("llvos-opt", "-passes=verify", bc, "-disable-output")
        check("define i64 @twice" in invoke("llvos-dis", bc, "-o", "-")[0], bc)
        invoke("llvos-link", bc, src, "-o", job)
        invoke("llvos", "--check-image", job)
        flag = f"--link-llvm={bc}"
        ref, _ = invoke("llvos", "--run-ref", src, 3, flag)
        check(ref == "6\n", ref)
        launch = [mpi, "-n", 3]
        capture = root / "dump"
        out, _ = invoke(*launch, "llvos-lli", "--llvos-broadcast", flag, src)
        check(out == ref, out)
        report, _ = invoke("llvos", "--inspect", job, 3, 1, "--jit-dump", capture, "--json")
        doc = json.loads(report)
        check(doc["functions"][0]["name"] == "@twice" and doc["processes"] == 2 and
              doc["rank"] == 1 and doc["symbol"] == f'llvos_entry_v{doc["generation"]}_{doc["runtime"]}', report)
        for file in ["source.ll", "rank.ll", "rank-O2.ll"]:
            invoke(llvm / "opt", "-passes=verify", "-disable-output", capture / file)
        invoke("llvos", "--embed-image", job, "-o", exe, limit=90)
        # Ordinary LLVM still uses the configured tools, including llc for linking.
        ordinary = cwd / "ordinary.ll"
        ordinary.write_text("define i32 @main() { ret i32 7 }\n")
        invoke("llvos", ordinary, "-o", cwd / "host")
        invoke(cwd / "host", success=False, expected_exit=7)

        # A missing local archive must not silently fall back to the build.
        archive = lib / "libllo1_cpu.a"
        archive.rename(cwd / archive.name)
        doctor(failure=archive.name)
        invoke("llvos", step, "-o", cwd / "missing", success=False)
        check(not (cwd / "missing").exists(), "linked despite missing runtime archive")
        archive.write_bytes(b"this is not an archive")
        doctor(failure=archive.name)
        (cwd / archive.name).rename(archive)
        tool = lib / "bin/llvos-import"
        tool.rename(cwd / tool.name)
        doctor("runtime", failure="llvos-import")
        doctor("application")
        invoke("llvos", "--check", src, flag, success=False)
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
        versions = doctor("application", failure="LLO versions")
        check({k for k, v in versions.items() if v["status"] == "error"} ==
              {"LLO versions", "LLVM library", "MPI library"}, versions)
        (cwd / run_tool.name).rename(run_tool)
        # The application can run even while the entire SDK is absent.
        prefix.rename(staged)
        out, _ = invoke(*launch, exe)
        check(out == ref, out)
        print("Relocated SDK, LLVM aliases, rank dumps, independent application and diagnostics passed", flush=True)

        invoke(*cmd, prefix, "--component", "Runtime")
        check_license()
        check(not (tools / "llvos-as").exists() and not (lib / "llvos.link").exists(), prefix)
        missing = dict(clean, LLVM_CONFIG=str(cwd / "no-llvm"))
        doctor("runtime", env=missing)
        doctor("source", failure="source reader", env=missing)
        doctor(failure="link configuration")
        out, _ = invoke(*launch, "llvos-lli", "--llvos-per-rank", flag, src, env=missing)
        check(out == ref, out)
        out, _ = invoke(*launch, "llvos-image", job, env=missing)
        check(out == ref, out)
        print("Runtime-only install accepts source and Images without external LLVM tools", flush=True)


if __name__ == "__main__":
    main(*(Path(p).absolute() for p in sys.argv[1:]))
