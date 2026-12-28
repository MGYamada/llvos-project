"""Run the same unmodified tool invocations with both PATH selections."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile

from llvm_input import HELLO, INVALID, MODULES
from native import check


def main(tools, stock):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name in ("llvm-as", "llvm-dis", "opt", "lli"):
            check(not (stock / name).samefile(tools / name), f"recursive baseline: {name}")

        def invoke(directory, args, data):
            # The program has to see both the caller's argv and stdin.
            env = dict(os.environ, PATH=f"{directory}:{stock}:" + os.environ["PATH"])
            p = subprocess.run(args, cwd=root, env=env, input=data, capture_output=True, timeout=20)
            return p.returncode, p.stdout, p.stderr

        def compare(*args, data=b"", success=True):
            expected = invoke(stock, args, data)
            actual = invoke(tools, args, data)
            check((expected[0] == 0) == success, (args, expected[0], expected[2]))
            check(actual == expected, (args, data[:80], expected[0], actual[0],
                                       expected[1][:160], actual[1][:160], expected[2], actual[2]))
            return actual[1]

        for name in ("llvm-as", "llvm-dis", "opt", "lli"):
            for flag in ("--help", "--version"):
                compare(name, flag)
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
        for directory in (stock, tools):
            plain = root / "default.ll"
            plain.write_text(HELLO)
            dest = plain.with_suffix(".bc")
            check(invoke(directory, ["llvm-as", plain.name], b"") == (0, b"", b""), directory)
            result = dest.read_bytes()
            if directory == stock:
                default = result
            else:
                check(result == default and result, "implicit llvm-as output changed")
            dest.unlink()
        compare("llvm-as", src.name, "-o", "host.bc")
        compare("lli", "--jit-kind=orc", "host.bc")
        compare("lli", "host.bc", "-x", "--llvos-broadcast", success=False)
        compare("lli", "missing.bc", success=False)
        compare("opt", "-passes=unknown-pass", "host.bc", success=False)
        compare("llvm-dis", "-", "-o", "-", data=b"not bitcode", success=False)
        compare("llvm-as", "-", "-o", "-", data=INVALID[0].encode(), success=False)
        src.write_text("declare i32 @getchar()\ndefine i32 @main() {\n"
                       "  %v = call i32 @getchar()\n  ret i32 %v\n}\n")
        compare("lli", src.name, data=b"x", success=False)
        for directory in (stock, tools):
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
