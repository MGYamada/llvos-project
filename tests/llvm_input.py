"""Compare the host path to the pinned LLVM reader and host compiler."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from native import ROOT, check, run


CLI = ROOT / ".lake/build/bin/llvos"

HELLO = r'''@msg = private constant [6 x i8] c"hello\00"
declare i32 @puts(ptr)
define i32 @main(i32 %argc, ptr %argv) {
entry:
  %status = call i32 @puts(ptr @msg)
  %one = icmp eq i32 %argc, 1
  br i1 %one, label %f, label %g
f:
  br label %exit
g:
  br label %exit
exit:
  %code = phi i32 [ 0, %f ], [ %argc, %g ]
  ret i32 %code
}
'''
MODULES = [
    HELLO,
    '',
    'source_filename = "first\ndefine llo @boot() {\n}"\ndefine i32 @main() { ret i32 0 }\n',
    'target datalayout = "e-p:64:64-i64:64"\n@x = global [2 x i64] [i64 1, i64 2]\n'
    '@alias = alias [2 x i64], ptr @x\n'
    'define i64 @get() { %v = load i64, ptr @alias, align 8\nret i64 %v }\n',
    '; define llo @boot() { }\n@boot = global i1 true\n',
    'source_filename = "define llo @boot()"\n'
    'define i64 @identity(i64 %x) { ret i64 %x }\n'
    'define i32 @boot() { ret i32 0 }\n',
    '@"define llo @boot()" = private constant i8 1\n'
    'define i64 @"two words"(i64 %0) #0 {\n  %2 = add i64 %0,\n  2\n  ret i64 %2\n}\n'
    'attributes #0 = { nounwind }\n!named = !{!0}\n!0 = !{!"meta"}\n',
    'declare i32 @personality(...)\ndeclare void @action()\n'
    'define void @f() personality ptr @personality {\n'
    '  invoke void @action() to label %ok unwind label %err\nok: ret void\n'
    'err: %e = landingpad {ptr, i32} cleanup\n  resume {ptr, i32} %e\n}\n',
]
INVALID = [
    'define i32 @f() { ret i64 42 }\n',
    'define i64 @f(i1 %cond) {\n  br i1 %cond, label %a, label %b\n'
    'a: %x = add i64 1, 2\n  br label %b\nb: ret i64 %x\n}\n',
]


def check_host_bitcode(root, llvm, env):
    src, bc = root / "phi.ll", root / "phi.bc"
    # Both predecessors must be listed. Disassembly alone accepts the broken PHI.
    for valid in (True, False):
        src.write_text(HELLO if valid else HELLO.replace(", [ %argc, %g ]", ""))
        run([llvm / "llvm-as", "--disable-verify", src, "-o", bc])
        run([llvm / "llvm-dis", bc, "-o", "-"])
        for path in (src, bc):
            out, err = run([CLI, "--check", path], env=env, success=valid)
            check((out == f"{path}: OK\n" and not err) if valid else
                  (not out and "PHINode" in err), (out, err))
            out, err = run([CLI, "--check", path, "--json"], env=env, success=valid)
            result = json.loads(out)
            check(not err and result["status"] == ("accepted" if valid else "rejected"), result)
            if not valid:
                diag, = result["diagnostics"]
                check(diag["code"] == "syntax" and "PHINode" in diag["message"], result)
            out, err = run([CLI, "--emit-llvm", path, 1, 0], env=env, success=valid)
            check(("phi i32" in out and not err) if valid else
                  (not out and "PHINode" in err), (out, err))
        if valid:
            check(out.startswith("; ModuleID = 'input.bc'") and
                  out == run([CLI, "--emit-llvm", bc, 1, 0], env=env)[0], out)
        if not valid:
            exe = root / "broken"
            _, err = run([CLI, bc, "-o", exe], env=env, success=False)
            check("PHINode" in err and not exe.exists(), err)


def main(config, llvm, cc):
    env = dict(os.environ, LLVOS_LINK_CONFIG=config)
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        check_host_bitcode(root, llvm, env)
        generated, _ = run([CLI, "--emit-llvm", ROOT / "examples/memory.llo", 2, 0], env=env)
        for source in [*MODULES, *INVALID, generated]:
            for ext in (".ll", ".llo"):
                path = root / ('input "quoted"' + ext)
                path.write_text(source)
                expected = source not in INVALID
                run([llvm / "llvm-as", "--disable-output", path], success=expected)
                out, err = run([CLI, "--check", path, "--json"], env=env, success=expected)
                result = json.loads(out)
                check(not err and result["status"] == ("accepted" if expected else "rejected"), result)
                if expected:
                    ir, _ = run([CLI, "--emit-llvm", path, 1, 0], env=env)
                    check(ir == source, "changed plain LLVM IR")
                else:
                    check(result["diagnostics"][0]["code"] == "syntax", result)
        raw = b"; legacy bytes \xff\r\ndefine i32 @main() { ret i32 42 }\r\n"
        for ext in (".ll", ".llo"):
            path = root / ("raw" + ext)
            path.write_bytes(raw)
            run([llvm / "llvm-as", "--disable-output", path])
            run([CLI, "--check", path], env=env)
            emitted = subprocess.run([CLI, "--emit-llvm", path, "1", "0"],
                                     env=env, capture_output=True, timeout=10, check=True)
            check(emitted.stdout == raw, "failed to preserve non-UTF8 LLVM comments")
            run([CLI, path, "-o", root / "raw"], env=env)
            run([root / "raw"], success=False, expected_exit=42)
        src = root / "host.ll"
        src.write_text(HELLO)
        obj, reference = root / "llvm.o", root / "reference"
        run([llvm / "llc", "-filetype=obj", "-relocation-model=pic", src, "-o", obj])
        run([cc, obj, "-o", reference])
        for suffix in (".ll", ".llo"):
            path = src.with_suffix(suffix)
            path.write_text(HELLO)
            exe = root / "hello"
            run([CLI, path, "-o", exe], env=env)
            for args in ([], ["a", "b"]):
                def execute(cmd):
                    p = subprocess.run([cmd, *args], capture_output=True, timeout=10)
                    return p.returncode, p.stdout, p.stderr
                check(execute(exe) == execute(reference) ==
                      (3 if args else 0, b"hello\n", b""), "host result")
            run([CLI, path, "-o", path], success=False, env=env)
            check(path.read_text() == HELLO, "overwrote input")
        for module, stage in [
            ("declare i64 @library(i64)\n", "host link failed"),
            ("declare i32 @absent_llvos_external()\n"
             "define i32 @main() { %x = call i32 @absent_llvos_external()\nret i32 %x }\n",
             "host link failed"),
            ('target triple = "no-such-arch-unknown-unknown"\n'
             'define i32 @main() { ret i32 0 }\n', "LLVM code generation failed"),
        ]:
            src.write_text(module)
            run([CLI, "--check", src], env=env)
            _, err = run([CLI, src, "-o", root / "library"], env=env, success=False)
            check(stage in err, err)
        missing = dict(env, LLVM_CONFIG=str(root / "missing-llvm-config"))
        out, _ = run([CLI, "--check", src, "--json"], env=missing, success=False)
        result = json.loads(out)
        check(result["status"] == "error" and "LLVM_CONFIG" in result["diagnostics"][0]["message"],
              result)
        for name in ("memory", "control-loop", "decision"):
            run([CLI, "--check", ROOT / "examples" / (name + ".llo")], env=missing)
        typo = """llo 1
define i64 @inc(i64 %x) {
  %y = addd i64 %x, 1
  ret i64 %y
}
define llo @boot() {
  %t = spawn @inc(i64 %pid) on all
  wait %t
  ret void
}
"""
        src.write_text(typo)
        for settings in (env, missing):
            out, _ = run([CLI, "--check", src, "--json"], env=settings, success=False)
            result = json.loads(out)
            diag, = result["diagnostics"]
            check(result["status"] == "rejected" and diag["code"] == "unknown-instruction"
                  and diag["line"] == 3 and "addd" in diag["message"]
                  and "'add', 'sub'" in diag["suggestion"], result)
            _, err = run([CLI, "--check", src], env=settings, success=False)
            check("line 3" in err and "addd" in err and diag["suggestion"] in err, err)
        src.write_text(typo.replace("addd", "shl"))
        run([CLI, "--check", src], env=env)
        out, _ = run([CLI, "--check", src, "--json"], env=missing, success=False)
        check(json.loads(out)["status"] == "error" and "LLVM_CONFIG" in out, out)
        # Keep LLVM diagnostics at their original line despite extension lines before them.
        src.write_text("llo 1\nsystem @s = ring 1\ndefine i64 @bad() { ret i32 1 }\n"
                       "define llo @boot() {\nret void\n}\n")
        out, _ = run([CLI, "--check", src, "--json"], env=env, success=False)
        check(json.loads(out)["diagnostics"][0]["line"] == 3, out)
        src.write_text("llo 1\ndefine llo @boot() {\nwait %bad\nret void\n}\n")
        out, _ = run([CLI, "--check", src, "--json"], success=False, env=env)
        check(json.loads(out)["diagnostics"][0]["code"] == "unknown-ticket", out)
    print("Checked .ll/.llo/.bc parity, IR preservation, diagnostics and host execution")


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]), sys.argv[3])
