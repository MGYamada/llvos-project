"""Check LLVOS command identity, PATH isolation and opt-in LLVM CLI parity."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from llvm_input import HELLO, INVALID, MODULES
from support import check


def main(tools, stock):
    version = subprocess.check_output([stock / "llvm-config", "--version"]).strip()
    compat = tools.parent / "compat/bin"
    names = {"llvm-as": "llvos-as", "llvm-dis": "llvos-dis", "opt": "llvos-opt", "lli": "llvos-lli"}
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name, command in names.items():
            check(not os.path.lexists(tools / name), f"stale LLVM alias: {name}")
            check(shutil.which(name, path=f"{tools}:{stock}") == str(stock / name), name)
            check((compat / name).samefile(tools / command), f"unexpected compatibility tool: {name}")
            check(not (stock / name).samefile(compat / name), f"recursive baseline: {name}")

        def invoke(directory, args, data):
            # The program has to see both the caller's argv and stdin.
            env = dict(os.environ, PATH=f"{directory}:{stock}:" + os.environ["PATH"])
            p = subprocess.run(args, cwd=root, env=env, input=data, capture_output=True, timeout=20)
            return p.returncode, p.stdout, p.stderr

        def compare(*args, data=b"", success=True):
            expected = invoke(stock, args, data)
            actual = invoke(compat, args, data)
            check((expected[0] == 0) == success, (args, expected[0], expected[2]))
            check(actual == expected, (args, data[:80], expected[0], actual[0],
                                       expected[1][:160], actual[1][:160], expected[2], actual[2]))
            if args[1:] not in [("--help",), ("--version",)]:
                named = invoke(tools, [names[args[0]], *args[1:]], data)
                check(named == expected, (args, "prefixed command", named[0], named[2]))
            return actual[1]

        for name, command in names.items():
            for flag in ("--help", "--version"):
                compare(name, flag)
                status, out, err = invoke(tools, [command, flag], b"")
                check(status == 0 and not err and out.startswith(b"LLVOS ") and
                      command.encode() in out and b"LLVM " + version in out, (command, flag, out, err))
                if flag == "--help" and name == "lli":
                    check(b"--llvos-broadcast" in out and b"--llvos-per-rank" in out, out)
                    check(b"--llvos-arg" in out, out)
                    check(b"LLVOS_MPI_START_TIMEOUT_SECONDS" in out and b"every rank" in out, out)
        src = root / 'input "quoted".llo'
        for case in [*MODULES, *INVALID]:
            src.write_text(case)
            compare("llvm-as", src.name, "-o", "-", success=case not in INVALID)
        for data in (b"; legacy \xff\r\ndefine i32 @main() { ret i32 0 }\r\n",
                     b"@__llvos_program = global i32 42\ndefine i32 @main() { ret i32 0 }\n",
                     b'@x = constant [6 x i8] c"hello\\00"\n' + HELLO.encode()):
            bc = compare("llvm-as", "-", "-o", "-", data=data)
            compare("llvm-as", "-o", "-", data=data)
            compare("llvm-dis", "-", "-o", "-", data=bc)
            compare("opt", "-O2", "-", "-o", "-", data=bc)
            compare("opt", "-passes=instcombine", "-S", data=bc)
            compare("lli", "-", data=bc)
        src.write_text(HELLO)
        for directory in (stock, compat, tools):
            plain = root / "default.ll"
            plain.write_text(HELLO)
            dest = plain.with_suffix(".bc")
            command = "llvos-as" if directory == tools else "llvm-as"
            check(invoke(directory, [command, plain.name], b"") == (0, b"", b""), directory)
            result = dest.read_bytes()
            if directory == stock:
                default = result
            else:
                check(result == default and result, "implicit llvm-as output changed")
            dest.unlink()
        compare("llvm-as", src.name, "-o", "host.bc")
        host = (root / "host.bc").read_bytes()
        for flags in (["-O3"], ["-passes=instcombine"], ["--passes", "instcombine"],
                      ["-p", "instcombine"], ["-strip-debug"], ["--time-passes=false"],
                      ["--unroll-count=3"]):
            compare("opt", *flags, "host.bc", "-o", "-")
            compare("opt", *flags, "-", "-o", "-", data=host)
            compare("opt", *flags, "-o", "-", data=host)
        for flags in (["-pass-remarks-output", "remarks.yaml"], ["-pass-remarks-filter", ".*"],
                      ["-mattr", "+neon"], ["-mattr", "-neon"], ["-pass-remarks-filter", "-o"],
                      ["-pass-remarks-filter", "-S"], ["-pass-remarks-filter", "--version"]):
            compare("opt", "-O2", *flags, "host.bc", "-o", "-")
            compare("opt", "-O2", *flags, "-o", "-", data=host)
        for alias in ("/dev/stdin", "/dev/fd/0"):
            for args, source in [(["llvm-as", alias, "-o", "-"], src),
                                 (["opt", "-O2", alias, "-o", "-"], root / "host.bc"),
                                 (["lli", alias], root / "host.bc")]:
                for directory in (stock, compat, tools):
                    cmd = names[args[0]] if directory == tools else args[0]
                    with source.open("rb") as stream:
                        p = subprocess.run([directory / cmd, *args[1:]], cwd=root, stdin=stream,
                                           capture_output=True, timeout=20)
                    actual = (p.returncode, p.stdout, p.stderr)
                    if directory == stock:
                        expected = actual
                    check(actual == expected, (args, directory, actual, expected))
        # Keep the writer open so reading even a byte would block the query.
        reader, writer = os.pipe()
        try:
            for directory, tool in [(tools, "llvos-opt"), (compat, "opt")]:
                for flag in ("--help", "--version", "--print-passes", "--print-passes=1"):
                    p = subprocess.run([directory / tool, flag], stdin=reader,
                                       capture_output=True, timeout=10)
                    check(p.returncode == 0 and p.stdout, (tool, flag, p.stderr))
                    if flag == "--print-passes":
                        expected = invoke(stock, ["opt", flag], b"")
                        check(p.stdout == expected[1], tool)
                        if tool == "opt":
                            check(p.stderr == expected[2], p.stderr)
                        else:
                            check(b"distributed" in p.stderr and b"-O2" in p.stderr and
                                  b"-passes=verify" in p.stderr, p.stderr)
                for flags in (["-o"], ["-passes"], ["-O4"], ["-O3", "--no-such-option"],
                              ["--time-passes=invalid"], ["-O3", "--verify-each=bad"],
                              ["--unroll-count=bad"], ["--unroll-count"],
                              ["--debug-pass-manager=invalid"], ["--time-passes=invalid", "-"]):
                    expected = invoke(stock, [stock / "opt", *flags], b"")
                    p = subprocess.run([directory / tool, *flags], stdin=reader,
                                       capture_output=True, timeout=10)
                    check(expected[0] == 1 and (p.returncode, p.stdout, p.stderr) == expected,
                          (tool, flags, p, expected))
        finally:
            os.close(reader)
            os.close(writer)
        compare("lli", "--jit-kind=orc", "host.bc")
        compare("lli", "host.bc", "--version", success=False)
        compare("lli", "host.bc", "-x", "--llvos-broadcast", success=False)
        compare("lli", "host.bc", "--llvos-arg=N=512", success=False)
        compare("lli", "host.bc", "--llvos-arg", "N=512", success=False)
        compare("lli", "--llvos-arg=N=512", "host.bc", success=False)
        compare("lli", "missing.bc", success=False)
        compare("opt", "-passes=unknown-pass", "host.bc", success=False)
        compare("llvm-dis", "-", "-o", "-", data=b"not bitcode", success=False)
        compare("llvm-as", "-", "-o", "-", data=INVALID[0].encode(), success=False)
        src.write_text("declare i32 @getchar()\ndefine i32 @main() {\n"
                       "  %v = call i32 @getchar()\n  ret i32 %v\n}\n")
        compare("lli", src.name, data=b"x", success=False)
        for directory in (stock, compat):
            result = invoke(directory, ["sh", "-ec",
                            "opt -passes=instcombine host.bc -o - | llc -filetype=obj -o out.o -"], b"")
            check(result == (0, b"", b""), result)
            obj = (root / "out.o").read_bytes()
            if directory == stock:
                baseline = obj
            else:
                check(baseline == obj and obj, "ordinary object pipeline changed")
        print("LLVM CLI parity: diagnostics, raw bytes, pipes, tool options, argv and program stdin")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
