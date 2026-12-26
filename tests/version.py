"""Keep the build metadata and all CLI version banners in agreement."""

import re
import sys

from native import ROOT, check, run


def main(cmake):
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
    print(f"{cmake} matches Lake, CMake, --version and help")


if __name__ == "__main__":
    main(sys.argv[1])
