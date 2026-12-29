#!/usr/bin/env python3
"""Assemble LLVOS artifacts offline. Never query a driver or a device."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def manifest(path, kind):
    info = json.loads(Path(str(path) + ".json").read_text())
    require(info["version"] == 1 and info["format"] == kind and info["architecture"] == "sm_80"
            and info["bytes"] == path.stat().st_size, f"wrong manifest for {path}")
    return info


def assemble(directory, ptx, tile):
    a, b = manifest(ptx, "PTX"), manifest(tile, "Tile IR")
    require(a["kernels"] and a["kernels"] == b["kernels"] and a["threads"] == b["tileShape"][0],
            "kernel contracts differ")
    require(b["bytecode"] == "13.2" and tile.read_bytes()[:12] == b"\x7fTileIR\0\r\x02\0\0",
            "unexpected Tile IR encoding")

    def invoke(name, *args):
        # Explicit binary directory. No runtime, management utility, helper
        # process from the input or device detection command is invoked.
        return subprocess.run([directory / name, *args], check=True, text=True,
                              stdout=subprocess.PIPE, timeout=90).stdout

    report = {"mode": "offline", "architecture": "sm_80", "llvm": a["llvm"],
              "tileIR": b["bytecode"], "kernels": a["kernels"]}
    text = invoke("tileirdisasm", tile)
    entries = re.split(r"(?m)^entry @", text)[1:]
    require(len(entries) == len(a["kernels"]), "unexpected number of Tile IR entries")
    for body, kernel in zip(entries, a["kernels"]):
        name = kernel["kernel"]
        require(body.startswith(name + "(") and ".entry " + name + "(" in ptx.read_text(),
                f"missing entry {name}")
        require("get_tile_block_id" in body and "cmpi less_than" in body
                and "store_ptr_tko" in body, f"incomplete masked store in {name}")
        if "read" in kernel["access"]:
            require("load_ptr_tko" in body and " token=" in body, f"missing load token in {name}")

    with tempfile.TemporaryDirectory() as tmp:
        for tool, src in (("ptxas", ptx), ("tileiras", tile)):
            dst = Path(tmp) / f"{tool}.cubin"
            invoke(tool, "--gpu-name=sm_80", src, "-o", dst)
            data = dst.read_bytes()
            require(data[:5] == b"\x7fELF\x02" and int.from_bytes(data[18:20], "little") == 190,
                    f"{tool} did not produce a 64-bit CUDA object")
            require(all(k["kernel"].encode() + b"\0" in data for k in a["kernels"]),
                    f"missing symbol in {tool} output")
            report[tool] = {"version": invoke(tool, "--version").strip(),
                            "inputSha256": sha256(src.read_bytes()).hexdigest(),
                            "cubinSha256": sha256(data).hexdigest(), "bytes": len(data)}
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cuda-bin", required=True, type=Path,
                        help="directory containing ptxas, tileiras and tileirdisasm")
    parser.add_argument("ptx", type=Path)
    parser.add_argument("tile", type=Path)
    args = parser.parse_args()
    print(json.dumps(assemble(args.cuda_bin.absolute(), args.ptx.absolute(), args.tile.absolute()), indent=2))
