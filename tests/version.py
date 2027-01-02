"""Keep the build metadata and all CLI version banners in agreement."""

import re
import sys
from pathlib import Path

from support import ROOT, check, run


def main(cmake, tools, llvm):
    # The root declaration precedes the first table. Python 3.9 has no tomllib.
    root = (ROOT / "lakefile.toml").read_text().split("[[", 1)[0]
    versions = re.findall(r'^version\s*=\s*"([^"]+)"\s*$', root, re.MULTILINE)
    check(versions == [cmake], (versions, cmake))
    cli = ROOT / ".lake/build/bin/llvos"
    banner = f"LLVOS {cmake}\n"
    out, err = run([cli, "--version"])
    check(out == banner and not err, (out, err, banner))
    for flag in ("--help", "-h"):
        out, err = run([cli, flag])
        check(out.startswith(banner + "\n") and "llvos --version\n" in out and not err, (out, err))
    # The native driver embeds the CMake version separately from the
    # Lean executable. Check every public compiler command, including link.
    for name in ("llvos", "llvos-as", "llvos-dis", "llvos-opt", "llvos-lli", "llvos-link"):
        expected = banner if name == "llvos" else f"LLVOS {cmake} ({name}, LLVM {llvm})\n"
        out, err = run([tools / name, "--version"])
        check(out == expected and not err, (name, out, err, expected))
        out, err = run([tools / name, "--help"])
        check(out.startswith(expected) and not err, (name, out, err))
    print(f"{cmake} matches Lake, CMake, Lean and all six compiler commands")


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]), sys.argv[3])
