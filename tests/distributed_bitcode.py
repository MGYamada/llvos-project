"""Single-module LLVOS image preservation across unmodified LLVM tools."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from native import ROOT, check, run


def main(tools, stock):
    cli = tools / "llvos"
    assembler = tools / "llvos-as"
    opt = tools / "llvos-opt"
    compat = tools.parent / "compat/bin"
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)

        def image(path):
            ir, _ = run([stock / "llvm-dis", path, "-o", "-"])
            check("@llvm.used =" in ir, ir[:500])
            payload = re.search(r'c"LLVOS\|1\|([PC])\|([0n123szicp])\|(\d+)\|([^"]+)"', ir)
            check(payload, ir[:500])
            kind, policy, length, text = payload.groups()
            body = re.sub(r'\\([0-9A-Fa-f]{2})', lambda m: chr(int(m.group(1), 16)), text)
            check(len(body.encode()) == int(length), length)
            decoded = json.loads(body)
            check(("control" if kind == "C" else "program") in decoded, kind)
            return policy, body

        def check_opt_inputs(inputs, program):
            target = root / "opt-input.bc"
            for path in inputs:
                data = path.read_bytes()
                for args, stdin in [([path], b""), (["-"], data), ([], data)]:
                    # Unsupported flags must fail before touching the output,
                    # even if stock opt could optimize the container itself.
                    for flags in (["-passes=licm"], ["-passes=instcombine,licm"], ["--passes", "licm"],
                                  ["-p", "licm"], ["-strip-debug"], ["-time-passes=false"],
                                  ["-unroll-count=3"], ["-mtriple", "aarch64-unknown-linux-gnu"]):
                        p = subprocess.run([opt, *flags, *args, "-o", "-"], input=stdin,
                                           capture_output=True, timeout=20)
                        check(p.returncode == 1 and not p.stdout and
                              flags[-1].encode() in p.stderr and b"-O2" in p.stderr and
                              b"distributed" in p.stderr, (path, flags, args, p.returncode, p.stderr))
                    for flags, policy in [(["-O2"], "2"), (["-passes=default<O2>"], "2"),
                                          (["-p", "default<O2>"], "2"),
                                          (["-passes=verify"], "0"), (["-passes", "verify"], "0")]:
                        subprocess.run([opt, *flags, *args, "-o", target], input=stdin,
                                       check=True, timeout=20)
                        check(image(target) == (policy, program), (path, flags, args))
            data = inputs[1].read_bytes()
            for tool in (opt, compat / "opt"):
                for existing in (False, True):
                    target = root / f"rejected-{existing}.bc"
                    if existing:
                        target.write_bytes(b"keep")
                    p = subprocess.run([tool, "-passes=licm", "-o", target], input=data,
                                       capture_output=True, timeout=20)
                    check(p.returncode == 1 and not p.stdout and b"-passes=licm" in p.stderr, p.stderr)
                    check((target.read_bytes() == b"keep") if existing else not target.exists(), target)

        # A dynamic borrow survives the bitcode boundary, including the
        # runtime diagnostic. Changing the version cannot make it ABI 8.
        src = ROOT / "examples/window-blocks.llo"
        short = root / "profile.llo"
        short.write_text(src.read_text().replace("65536", "511"))
        profile = root / "profile.bc"
        run([opt, "-O2", short, "-o", profile])
        _, err = run([cli, "--run-ref", profile, 4], success=False)
        line = next(i for i, s in enumerate(short.read_text().splitlines(), 1) if " from %" in s)
        check(f"line {line}: read window iteration 2, offset 256 count 256 outside slice of length 511" in err, err)
        fake = root / "mislabelled.ll"
        plain = run([stock / "llvm-dis", profile, "-o", "-"])[0]
        fake.write_text(plain.replace(r"version\22:9", r"version\22:8"))
        _, err = run([cli, "--check", fake], success=False)
        check("requires LLVOS image version 9" in err, err)

        for name in ("control", "llvm-worker"):
            src = ROOT / f"examples/{name}.llo"
            path = root / "mixed input.ll"
            path.write_bytes(src.read_bytes())
            bc = root / "mixed input.bc"
            run([assembler, path], env=dict(os.environ, LLVOS_PLACEMENT="invalid"))
            policy, program = image(bc)
            check(policy == "0", policy)
            # Both command spellings accept the same source and bitcode.
            alias = root / "alias.bc"
            run([compat / "llvm-as", path, "-o", alias])
            check(alias.read_bytes() == bc.read_bytes(), "compatibility assembler changed the module")
            plain = run([stock / "llvm-dis", bc, "-o", "-"])[0]
            for dis in (tools / "llvos-dis", compat / "llvm-dis"):
                check(run([dis, bc, "-o", "-"])[0] == plain, dis)
            # Keep a valid LLVM type, byte count and JSON document so
            # admission must actually decode and recheck the stored image.
            outer = plain
            data = json.loads(program)
            key, kind = ("control", "C") if "control" in data else ("program", "P")
            data[key]["launch"] = dict(placement=None, hostLimit=120,
                                       windows=dict(messages=True, shared=True, rma=True))
            configured = json.dumps(data, sort_keys=True, separators=(",", ":"))
            for body, reason in [(configured, "launch options"), (program + " ", "noncanonical")]:
                payload = f"LLVOS|1|{kind}|0|{len(body.encode())}|{body}"
                escaped = payload.replace('"', r'\22')
                value = f'[{len(payload.encode())} x i8] c"{escaped}"'
                injected = root / "injected.ll"
                injected.write_text(re.sub(r'\[\d+ x i8\] c"LLVOS\|[^"]*"', lambda _: value, outer))
                invalid = root / "injected.bc"
                run([stock / "llvm-as", injected, "-o", invalid])
                for command in ([cli, "--check", invalid], [opt, "-O2", invalid, "-disable-output"]):
                    _, why = run(command, success=False)
                    check(reason in why and "Reassemble" in why, (name, why))
            reference, _ = run([cli, "--run-ref", src, 3])
            ir, _ = run([cli, "--emit-llvm", src, 3, 1])
            # The previous reader wrote these legacy instructions with ABI 8.
            older = root / "abi8.ll"
            older.write_text(plain.replace(r"version\22:9", r"version\22:8"))
            check(older.read_text() != plain, "expected ABI 9")
            run([cli, "--check", older])
            check(run([cli, "--run-ref", older, 3])[0] == reference, name)
            check(run([cli, "--emit-llvm", older, 3, 1])[0] == ir, name)
            standard = stock / "opt"
            for first, second in [(standard, standard), (opt, standard), (standard, opt),
                                  (opt, opt), (compat / "opt", standard)]:
                expected = "0" if first == second == standard else "2"
                text, temp = root / "roundtrip.ll", root / "roundtrip.bc"
                stage, final = root / "stage.bc", root / "final.bc"
                run([first, "-O2", bc, "-o", stage])
                run([stock / "llvm-dis", stage, "-o", text])
                run([stock / "llvm-as", text, "-o", temp])
                check(image(temp) == ("0" if first == standard else "2", program), name)
                run([second, "-O2", temp, "-o", final])
                run([stock / "opt", "-passes=verify", "-disable-output", final])
                check(image(final) == (expected, program), (first, second))
                checked, _ = run([cli, "--check", final, "--json"])
                check(json.loads(checked)["status"] == "accepted", checked)
                for file in (text, final):
                    result, _ = run([cli, "--run-ref", file, 3])
                    check(result == reference, result)
                generated, _ = run([cli, "--emit-llvm", final, 3, 1])
                check(generated == ir, "projection changed")
            raw = subprocess.check_output([assembler, "-o", "-"], input=src.read_bytes(), timeout=20)
            streamed = subprocess.check_output([opt, "-O2", "-", "-o", "-"], input=raw, timeout=20)
            pipe = root / "no-extension"
            pipe.write_bytes(streamed)
            check(image(pipe) == ("2", program), "binary pipe changed the image")
            run([opt, "-O2", src, "-o", temp])
            check(image(temp) == ("2", program), "opt from source")
            run([opt, "-S", "-O2", bc, "-o", text])
            check(run([cli, "--run-ref", text, 3])[0] == reference, "textual opt output")
            run([assembler, text, "-o", temp])
            check(image(temp) == ("2", program), "LLVOS reassembly changed the JIT policy")

        original, _ = run([stock / "llvm-dis", bc, "-o", "-"])
        recovered = root / "recovered.ll"
        recovered.write_text(original)
        check_opt_inputs([path, bc, recovered], program)
        # Separate option values can appear on either side of the input
        # or constitute the only apparent positional argument.
        for option, value in [("-pass-remarks-output", root / "remarks.yaml"),
                              ("-pass-remarks-filter", ".*"), ("-mattr", "+neon"),
                              ("-pass-remarks-filter", "-o"), ("-pass-remarks-filter", "--version"),
                              ("-pass-remarks-filter", "-S"), ("-mattr", "-neon")]:
            for args in ([option, value, bc], [bc, option, value], [option, value, "-"],
                         [f"{option}={value}", bc], [option, value]):
                temp.write_bytes(b"unchanged")
                p = subprocess.run([opt, "-O2", *args, "-o", temp], input=bc.read_bytes(),
                                   capture_output=True, timeout=20)
                check(p.returncode == 1 and b"unsupported option" in p.stderr and
                      option.encode() in p.stderr and temp.read_bytes() == b"unchanged", (args, p))
        check(not (root / "remarks.yaml").exists(), "option probe wrote remarks")
        for alias in ("/dev/stdin", "/dev/fd/0"):
            for exe, flags, source, expected in [(assembler, [], path, "0"), (opt, ["-O2"], bc, "2")]:
                with source.open("rb") as stream:
                    subprocess.run([exe, *flags, alias, "-o", temp], stdin=stream, check=True, timeout=20)
                check(image(temp) == (expected, program), (exe, alias))
            with bc.open("rb") as stream:
                p = subprocess.run([opt, "-passes=licm", alias, "-o", temp], stdin=stream,
                                   capture_output=True, timeout=20)
            check(p.returncode == 1 and b"unsupported option" in p.stderr, p)
        legacy = root / "legacy.ll"
        for policy in ("0", "9"):
            legacy.write_bytes(b"; caf\xe9\n" + original.replace("|P|0|", f"|P|{policy}|").encode())
            if policy == "0":
                run([cli, "--check", legacy])
                check(run([cli, "--run-ref", legacy, 3])[0] == reference, legacy)
                run([cli, legacy, "-o", root / "legacy"])
            else:
                _, err = run([cli, "--check", legacy], success=False, expected_exit=1)
                check("unknown JIT policy" in err, err)

        kept = root / "retained.ll"
        kept.write_text(original.replace("[1 x ptr] [ptr @__llvos_program]",
                                         "[2 x ptr] [ptr @__llvos_program, ptr @keep]") +
                        "\n@keep = private constant i64 6\n")
        run([opt, "-O2", kept, "-o", temp])
        check(image(temp) == ("2", program), "unexpected change to checked program")
        preserved = run([stock / "llvm-dis", temp, "-o", "-"])[0]
        check("ptr @keep" in preserved and "@keep = private constant i64 6" in preserved, kept)
        # Split the first source marker across a driver's 64 KiB read boundary.
        padded = root / "padded.llo"
        source = src.read_bytes()
        padded.write_bytes(b";" + b" " * (65533 - source.index(b"llo @boot")) + b"\n" + source)
        run([assembler, padded, "-o", temp])
        check(image(temp) == ("0", program), padded)

        # All of these damaged inputs are still valid LLVM, including a
        # callable main. None may be mistaken for an ordinary host program.
        bad = root / "damaged.ll"
        cases = [
            (original.replace("LLVOS|1", "LLVOS|9"), "container version"),
            (original.replace("LLVOS|", "BLVOS|"), "signature"),
            (original.replace("|P|0|", "|C|0|"), "program kind"),
            (original.replace("|P|0|", "|P|9|"), "policy"),
            (re.sub(r"\|P\|0\|\d", "|P|0|0", original), "length"),
            (original.replace("version\\22:9", "version\\22:7"), "version 7"),
            (original.replace("private constant", "private global"), "constant"),
            (original.replace("__llvos_program", "renamed_global"), "constant"),
            (original.replace(", section \"__DATA,__llvos\"", ""), "constant"),
            (re.sub(r"@llvm.used = .*", "", original), "llvm.used"),
        ]
        for changed, reason in cases:
            check(changed != original, reason)
            bad.write_text(changed + "\ndefine i32 @main() { ret i32 0 }\n")
            run([stock / "llvm-as", bad, "-o", temp])
            for command in ([cli, "--check", temp], [cli, temp, "-o", root / "bad"],
                            [opt, "-O2", temp, "-o", root / "bad"]):
                _, err = run(command, success=False)
                check(reason in err and not (root / "bad").exists(), (reason, err))

        before = bc.read_bytes()
        for command in ([cli, bc, "-o", bc], [opt, "-O2", bc, "-o", bc]):
            run(command, success=False)
            check(bc.read_bytes() == before, "overwrote input")
        alias = padded.with_suffix(".bc")
        alias.symlink_to(padded)
        content = padded.read_bytes()
        run([assembler, padded], success=False)
        check(padded.read_bytes() == content, "overwrote input through implicit output")
        truncated = root / "truncated.bc"
        truncated.write_bytes(before[:-4])
        _, err = run([cli, "--check", truncated], success=False)
        check("bitcode" in err.lower(), err)
        run([stock / "llvm-link", bc, bc, "-o", temp])
        _, err = run([cli, "--check", temp], success=False)
        check("multiple distributed programs" in err, err)

        # Unmarked bitcode also works with the original host linker.
        host = root / "host.ll"
        host.write_text("define i32 @main() { ret i32 17 }\n")
        run([stock / "llvm-as", host, "-o", temp])
        run([cli, temp, "-o", root / "host"])
        run([root / "host"], success=False, expected_exit=17)
        _, err = run([assembler, ROOT / "tests/invalid/partial-cotangent.llo", "-o", temp],
                     success=False)
        check("line 10" in err and "close %second" in err, err)
        print("Checked full-program round trips, policies, pipe I/O, host linking and malformed images")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
