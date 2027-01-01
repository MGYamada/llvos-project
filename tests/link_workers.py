"""One LLO entry, several LLVM libraries, one verified and replayable image."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from native import ROOT, check, rows, run


def main(tools, llvm, mpi):
    link, cli = tools / "llvos-link", tools / "llvos"
    env = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    original = ROOT / "examples/llvm-worker.llo"
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)

        def write(name, text):
            path = d / name
            path.write_text(text)
            return path

        def execute(*args, **kwargs):
            return run(args, env=kwargs.pop("env", env), cwd=d, **kwargs)

        def refuse(*files, reason):
            path = write("old output", "original")
            _, error = execute(link, *files, "-o", path, success=False, expected_exit=1)
            check(reason.lower() in error.lower() and path.read_text() == "original", (files, error))
            return error

        help_, _ = execute(link, "--help")
        check("llvos-link" in help_ and "LIBRARY" in help_, help_)
        ir, start, boot = original.read_text().removeprefix("llo 1\n").partition("define kernel")
        entry = write("entry 1.llo", "llo 1\n" + start + boot)
        library = write("library.ll", ir)
        worker = d / "library.bc"
        job = d / "linked.bc"
        execute(llvm / "llvm-as", library, "-o", worker)
        execute(link, entry, worker, "-o", job)
        execute(llvm / "opt", "-passes=verify", "-disable-output", job)
        info = json.loads(execute(cli, "--inspect", job, "--json")[0])
        check([site["line"] for site in info["calls"]] == [10, 13], info)
        check(info["workers"][0]["name"] == "@triangular", info)
        ref = rows(execute(cli, "--run-ref", original, 3)[0])
        check(ref[0, 0][-1] == (4, 20), ref)
        pipe = subprocess.run([link, library, "-", "-o", "-"], input=entry.read_bytes(),
                              capture_output=True, check=True, timeout=30, env=env, cwd=d)
        text_job = d / "from stdin.bc"
        text_job.write_bytes(pipe.stdout)
        for program in (job, text_job):
            check(rows(execute(cli, "--run-ref", program, 3)[0]) == ref, program)

        optimized, app = d / "fast.bc", d / "app"
        execute(tools / "llvos-opt", "-O2", job, "-o", optimized)
        execute(cli, optimized, "-o", app, limit=90)
        for i, command in enumerate(([tools / "llvos-lli", "--llvos-broadcast", original],
                                     [tools / "llvos-lli", "--llvos-per-rank", optimized], [app])):
            capture = d / f"trace-{i}"
            capture.mkdir()
            local = dict(env, **{f"LLVOS_{t}_TRACE": str(capture) for t in ("LIFETIME", "WINDOW", "PROTOCOL")})
            result, _ = execute(mpi, "-n", 3, *command, env=local)
            check(rows(result) == ref, result)
            execute(cli, "--check-traces", original if i == 0 else job, 3, capture, "--lifetime")

        # Keep slice syntax in the LLO entry while linking its input
        # initializer from an ordinary LLVM library.
        matrix = (ROOT / "examples/matmul.llo").read_text()
        init = matrix[matrix.index("define double "):matrix.index("define kernel ")]
        kernel = write("matrix.llo", matrix.replace(init, ""))
        initializer = write("init.ll", init.replace("f64", "double"))
        matrix_bc = d / "matrix.bc"
        execute(link, kernel, initializer, "-o", matrix_bc)
        report = json.loads(execute(cli, "--inspect", matrix_bc, "--json")[0])
        check(report["calls"][-1]["kernel"]["name"] == "@gemm" and
              report["workers"][0]["name"] == "@oneBased", report)
        out, _ = execute(mpi, "-n", 3, tools / "llvos-lli", "--llvos-broadcast", matrix_bc)
        check(rows(out) == {(0, 0): [(9, "f0x4064600000000000")]}, out)

        # Resolve a call from an ordinary definition in the entry through
        # a second library. All helpers are checked after LLVM resolution.
        mixed = write("mixed.llo", """llo 1
declare i64 @step(i64)
define i64 @triangular(i64 %n) {
  %a = call i64 @step(i64 %n)
  ret i64 %a
}
""" + start + boot)
        first = write("step.ll", """declare i64 @twice(i64)
define i64 @step(i64 %n) {
  %a = call i64 @twice(i64 %n)
  ret i64 %a
}
""")
        second = write("twice.ll", "define i64 @twice(i64 %n) { %a = add i64 %n, %n\nret i64 %a }\n")
        chain = d / "chain.bc"
        for files in ([mixed, first, second], [second, first, mixed]):
            execute(link, *files, "-o", chain)
            check(rows(execute(cli, "--run-ref", chain, 3)[0])[2, 2][0][1] == 4, files)
        fixture = ROOT / "tests/fixtures/clang"
        for name in ("macos", "linux", "macos-o0", "linux-o0"):
            execute(link, fixture / "boot.llo", fixture / (name + ".ll"), "-o", chain)
            check(rows(execute(cli, "--run-ref", chain, 3)[0])[4 % 3, 4][0][1] == 8, name)
        # A parameterized entry stays unbound in the linked image.
        profile = (ROOT / "examples/profile.llo").read_text()
        calc, marker, control = profile.removeprefix("llo 1\n").partition("define kernel")
        execute(link, write("profile.llo", "llo 1\n" + marker + control), write("calc.ll", calc), "-o", chain)
        value = rows(execute(cli, "--run-ref", chain, 3, "--llvos-arg=N=512")[0])
        check(value[0, 0][-1][1] == "f0x40b37d82b2245ead", value)
        print("Linked source, bitcode, Clang, helpers, binding, reference, ORC and replay passed", flush=True)

        why = refuse(entry, library, worker, reason="duplicate definition")
        check(str(library) in why and str(worker) in why and "@triangular" in why, why)
        refuse(entry, entry, worker, reason="multiple @boot")
        refuse(library, second, reason="missing define llo @boot")
        refuse(entry, job, reason="distributed image")
        refuse(entry, second, reason="@triangular")
        refuse(mixed, first, reason="@twice")
        refuse(mixed, write("wrong.ll", "define i32 @step(i32 %n) { ret i32 %n }"), reason="type mismatch")
        refuse(mixed, write("fast.ll", "define fastcc i64 @step(i64 %n) { ret i64 %n }"),
               reason="calling convention mismatch")
        refuse(entry, write("local.ll", "define internal i64 @triangular(i64 %n) { ret i64 %n }"),
               reason="private")
        for label, names in [("triple", ["aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu"]),
                             ("datalayout", ["e-p:64:64", "E-p:64:64"])]:
            a, b = [write(str(i) + ".ll", f'target {label} = "{s}"\n') for i, s in enumerate(names)]
            err = refuse(entry, a, b, worker, reason="mismatch")
            check(str(a) in err and str(b) in err, err)
        refuse(entry, write("ill.ll", "define i64 @triangular(i64 %x) {ret i8 1}"), reason="ill.ll")
        refuse(write("live.llo", entry.read_text().replace("  wait %task", "")), worker, reason="live.llo")
        before = entry.read_bytes()
        execute(link, entry, library, "-o", entry, success=False)
        check(before == entry.read_bytes(), entry)
        print("Link failures preserved all input and output files")


if __name__ == "__main__":
    main(*(Path(x).absolute() for x in sys.argv[1:]))
