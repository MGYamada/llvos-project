"""CPU tests only. Never initialize CUDA or try to discover physical devices."""

import json
import os
from pathlib import Path
import platform
import shutil
import sys
import tempfile

from native import ROOT, check, rows, run
from tile_ir import MASK, execute, read_tile


def check_colab(meta):
    """Check only the pinned input and CPU comparisons. Never run the driver or report cells."""
    path = ROOT / "notebooks/ptx-smoke-test.ipynb"
    notebook = json.loads(path.read_text(encoding="utf-8"))
    check(notebook["nbformat"] == 4 and notebook["metadata"]["accelerator"] == "GPU", path)
    cells = [c for c in notebook["cells"] if c["cell_type"] == "code"]
    check([c["id"] for c in cells] == ["fixture", "checks", "driver", "report"], path)
    offline = {}
    for cell in cells:
        check(not cell["outputs"] and cell["execution_count"] is None, cell["id"])
        code = compile("".join(cell["source"]), f"{path}#{cell['id']}", "exec")
        if cell["id"] in {"fixture", "checks"}:
            exec(code, offline)
    offline["check_fixture"]()
    # The fixture records its own compiler revision. Compare the call layout,
    # without requiring identical assembly formatting on every LLVM build.
    for field in ("architecture", "threads", "kernels"):
        check(offline["MANIFEST"][field] == meta[field], field)
    check(offline["CPU"] == dict(reference=44870400, native=44870400), path)

    guard = offline["GUARD"]
    words = [guard, 7, guard, guard]
    offline["check_words"]("offline", words, [7], 2)
    for i in range(len(words)):
        changed = words.copy()
        changed[i] ^= 1
        try:
            offline["check_words"]("offline", changed, [7], 2)
        except ValueError:
            continue
        raise AssertionError(f"undetected change to word {i}")


def main(tools, llvm, mpi):
    cli, lli = tools / "llvos", tools / "llvos-lli"
    source = ROOT / "examples/device.llo"
    clean = {k: v for k, v in os.environ.items() if not k.startswith("LLVOS_")}
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)

        def call(*args, **kw):
            return run(args, env=kw.pop("env", clean), cwd=root, **kw)

        system = platform.system()
        local = "arm64-apple-macosx" if system == "Darwin" else "aarch64-unknown-linux-gnu"
        if platform.machine() == "x86_64" and system == "Linux":
            local = "x86_64-unknown-linux-gnu"
        hello = ROOT / "examples/hello.llo"
        for target in ("arm64-apple-macosx", "aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu"):
            output = root / f"{target}.o"
            call(cli, "--emit-object", hello, 3, 1, "--target", target, "-o", output)
            header = output.read_bytes()[:32]
            meta = json.loads(Path(str(output) + ".json").read_text())
            check(meta["target"].startswith(target) and meta["rank"] == 1 and meta["size"] == 3 and
                  meta["entry"] == "llvos_entry_v1_1" and meta["bytes"] == output.stat().st_size, meta)
            if target.startswith("arm64-"):
                check(header[:8] == b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01" and meta["format"] == "Mach-O", header)
            else:
                machine = 183 if target.startswith("aarch64") else 62
                check(header[:5] == b"\x7fELF\x02" and int.from_bytes(header[18:20], "little") == machine, header)
            if target == local:
                exe = root / "run-object"
                cc = "/usr/bin/cc" if system == "Darwin" else shutil.which("cc")
                _, err = call(cc, "-I", tools.parent / "generated", ROOT / "tests/rank_object.c", output, "-o", exe)
                check("warning:" not in err, err)
                call(exe)

        untouched = root / "preserved"
        untouched.write_bytes(b"ok")
        for target, rank, reason in [("amdgcn", 1, "unsupported"), (local, 3, "rank")]:
            _, err = call(cli, "--emit-object", hello, 3, rank, "--target", target, "-o", untouched, success=False)
            check(untouched.read_bytes() == b"ok" and reason in err, err)

        # A hard link may share the input inode. A redirected sidecar must
        # not overwrite it, even when the first output path looks safe.
        copy = root / "copy.llo"
        copy.write_bytes(hello.read_bytes())
        link = root / "link"
        os.link(copy, link)
        call(cli, "--emit-object", copy, 1, 0, "--target", local, "-o", link)
        check(copy.read_bytes() == hello.read_bytes() != link.read_bytes(), copy)
        sidecar = root / "preserved.json"
        sidecar.symlink_to(copy)
        call(cli, "--emit-object", copy, 1, 0, "--target", local, "-o", untouched, success=False)
        check(copy.read_bytes() == hello.read_bytes() and untouched.read_bytes() == b"ok", copy)
        call(cli, "--emit-object", copy, 1, 0, "--target", local, "-o", copy, success=False)
        check(copy.read_bytes() == hello.read_bytes(), copy)

        job = root / "staged.bc"
        call(tools / "llvos-opt", "-O2", source, "-o", job)
        for n, size in [(1, 3), (256, 1), (513, 2), (769, 3)]:
            flag = f"--llvos-arg=N={n}"
            ref, _ = call(cli, "--run-ref", source, size, flag)
            check(rows(ref)[0, 0][0][1] == sum(x*x for x in range(n)), ref)
            capture = root / f"cpu-{n}"
            capture.mkdir()
            env = dict(clean, **{f"LLVOS_{t}_TRACE": str(capture) for t in ("WINDOW", "PROTOCOL", "LIFETIME")})
            out, _ = call(mpi, "-n", size, lli, "--llvos-broadcast", "--llvos-backend=cpu", flag, job, env=env)
            check(rows(out) == rows(ref), out)
            call(cli, "--check-traces", job, size, capture, flag, "--lifetime")

        for backend in ("nvptx", "tile"):
            out, err = call(mpi, "-n", 1, lli, "--llvos-broadcast", "--llvos-arg=N=513", job, ":",
                            "-n", 1, lli, "--llvos-broadcast", f"--llvos-backend={backend}", "--llvos-arg=N=513", job,
                            success=False, expected_exit=2, limit=20)
            check(not out and "is CPU-only" in err and "inconsistent" in err, err)

        def emit(path, *flags):
            ir = call(cli, "--emit-device-llvm", path, *flags)[0]
            check("nvptx64-nvidia-cuda" in ir and "@llvos_entry" not in ir and "%memory" not in ir, ir)
            device = root / "device.ll"
            device.write_text(ir)
            call(llvm / "opt", "-passes=verify", "-disable-output", device)
            ptx = root / "device.ptx"
            call(cli, "--emit-ptx", path, *flags, "-o", ptx)
            text = ptx.read_text()
            meta = json.loads(Path(str(ptx) + ".json").read_text())
            check(meta["architecture"] == "sm_80" and meta["format"] == "PTX" and meta["threads"] == 256, meta)
            check(all(x in text for x in (".target sm_80", "%ctaid.x", "%ntid.x", "%tid.x", "st.global")), text)
            for k in meta["kernels"]:
                check(f".entry {k['kernel']}(" in text and k["tail"] == "offset < count", k)
            return ir, text, meta

        ir, ptx, meta = emit(source, "--llvos-arg=N=513")
        check_colab(meta)
        check("add i64 %start, %delta" in ir and ir.count("icmp ult i64 %offset, %count") == 2, ir)
        check("ld.global" in ptx and ".entry llvos_map_1(" in ptx and ".entry llvos_fill_0(" in ptx, ptx)
        check(emit(job, "--llvos-arg=N=1") == (ir, ptx, meta), "device emission depends on the host launch")
        graph = ROOT / "examples/llvm-worker.llo"
        emit(graph)

        def tile(path, expected, *flags):
            output = root / "program.tileir"
            call(cli, "--emit-tile", path, *flags, "-o", output)
            content = output.read_bytes()
            info = json.loads(Path(str(output) + ".json").read_text())
            check(info["kernels"] == expected["kernels"] and info["bytes"] == len(content)
                  and info["tileShape"] == [256] and info["bytecode"] == "13.2", info)
            kernels = read_tile(content)
            check(list(kernels) == [k["kernel"] for k in info["kernels"]], info)
            return kernels, content

        kernels, content = tile(source, meta, "--llvos-arg=N=513")
        check(tile(job, meta, "--llvos-arg=N=1")[1] == content, "unstable Tile IR")
        for n, first, stride in ((1, 0, 1), (513, 257, 1), (256, MASK, 0)):
            values = execute(kernels["llvos_fill_0"], n, first, stride)
            check(values == [first + i*stride for i in range(n)], values)
            squares = execute(kernels["llvos_map_1"], n, src=values)
            check(squares == [i*i & MASK for i in values], squares)
        _, err = call(cli, "--emit-tile", graph, "-o", untouched, success=False)
        check("straight-line" in err and untouched.read_bytes() == b"ok", err)
        arith = root / "arith.llo"
        arith.write_text("""llo 1
define i64 @bits(i64 %i) {
  %a = sub i64 %i, 5
  %b = mul i64 %a, 37
  %c = lshr i64 %b, 9
  %d = xor i64 %c, 123
  %e = and i64 %d, 127
  %f = or i64 %e, 64
  %g.bit = icmp eq i64 %i, 0
  %g = zext i1 %g.bit to i64
  %h.bit = icmp ult i64 %b, 256
  %h = zext i1 %h.bit to i64
  %j = add i64 %f, %g
  %k = add i64 %j, %h
  ret i64 %k
}

define kernel @bits.each(write i64 %dst) {
  %absolute = add i64 %dst.base, %index
  %result = call i64 @bits(i64 %absolute)
  store i64 %result to %dst
  ret void
}

define llo @boot() {
  %x = alloc i64 513 across all
  %w = launch @bits.each(%x)
  wait %w
  %b = borrow.window read %x on 0 via messages
  %sum = reduce.add i64 %b
  close %b
  print i64 %sum
  release %x
  ret void
}
""")
        _, _, arithmetic = emit(arith)
        bits = next(iter(tile(arith, arithmetic)[0].values()))
        result = execute(bits, 513)
        ref, _ = call(cli, "--run-ref", arith, 2)
        check(sum(result) == rows(ref)[0, 0][0][1] == 55618, result)
        for i, actual in enumerate(result):
            b = (i-5)*37 & MASK
            check(actual == ((((b >> 9) ^ 123) & 127) | 64) + (i == 0) + (b < 256), (i, actual))
        # LLVM, including narrow signed arithmetic, and ordinary Clang
        # producers go through the same checked graph on both emitters.
        narrow = ROOT / "examples/device-llvm.llo"
        flag = "--llvos-arg=N=513"
        _, _, desc = emit(narrow, flag)
        kernel = next(iter(tile(narrow, desc, flag)[0].values()))
        values = execute(kernel, 513)
        for i, value in enumerate(values):
            x = (i-3+256) % 512 - 256
            check(value == ((x >> 2) if x < 0 else (x >> 2)*2) & MASK, (i, value))
        ref = rows(call(cli, "--run-ref", narrow, 2, flag)[0])
        check(ref[0, 0][0][1] == sum(values) & MASK == 7807, ref)
        check(rows(call(mpi, "-n", 2, lli, flag, narrow)[0]) == ref, ref)
        fixture = ROOT / "tests/fixtures/clang"
        for name in ("macos", "linux", "macos-o0", "linux-o0"):
            compiled = root / "twice.bc"
            call(tools / "llvos-link", fixture / "boot.llo", fixture / f"{name}.ll", "-o", compiled)
            _, _, desc = emit(compiled)
            kernel = next(iter(tile(compiled, desc)[0].values()))
            check(execute(kernel, 3, MASK - 1) == [MASK-3, MASK-1, 0], name)
        for path, flags, reason in [(hello, [], "bulk launch"),
                                    (ROOT / "examples/profile.llo", ["--llvos-arg=N=512"], "floating")]:
            _, err = call(cli, "--emit-ptx", path, *flags, "-o", untouched, success=False)
            check(untouched.read_bytes() == b"ok" and reason in err, err)


if __name__ == "__main__":
    main(*(Path(x).absolute() for x in sys.argv[1:]))
