"""Installed C, C++, LSP and opt clients of the same admission contract."""

import json
import os
from pathlib import Path
import platform
import re
import stat
import subprocess

from support import check


def clients(cmake, cwd, prefix, invoke):
    (cwd / "CMakeLists.txt").write_text("""cmake_minimum_required(VERSION 3.24)
project(Client LANGUAGES C CXX)
find_package(LLVOS CONFIG REQUIRED)
add_executable(check-file client.c)
target_link_libraries(check-file PRIVATE LLVOS::Check)
add_executable(check-buffer client.cpp)
target_compile_features(check-buffer PRIVATE cxx_std_17)
target_link_libraries(check-buffer PRIVATE LLVOS::Check)
""")
    (cwd / "client.c").write_text(r"""#include <llvos/check.h>
#include <errno.h>
#include <signal.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
int main(int argc, char **argv) {
    if (getenv("IGNORE_CHILD")) signal(SIGCHLD, SIG_IGN);
    if (llvos_check_api_version() != LLVOS_CHECK_API_VERSION) return 11;
    llvos_check_dispose(NULL);
    if (llvos_check_file(NULL, argv[2], 0, NULL) || errno != EINVAL) return 12;
    if (llvos_check_buffer(argv[1], NULL, 1, 0, NULL) || errno != EINVAL) return 13;
    const char *bad[] = {"--run-ref"};
    if (llvos_check_file(argv[1], argv[2], 1, bad) || errno != EINVAL) return 14;
    if (llvos_check_file("/missing/llvos", argv[2], 0, NULL) || errno != ENOENT) return 15;
    llvos_check_result *r = llvos_check_file(argv[1], argv[2], argc - 3, (const char *const *)(argv + 3));
    if (getenv("IGNORE_CHILD") && signal(SIGCHLD, SIG_IGN) != SIG_IGN) return 18;
    if (!r) { perror("llvos_check_file"); return 16; }
    if (strlen(llvos_check_json(r)) != llvos_check_json_size(r)) return 17;
    fwrite(llvos_check_json(r), 1, llvos_check_json_size(r), stdout);
    int status = llvos_check_exit_code(r);
    llvos_check_dispose(r);
    return status;
}
""")
    (cwd / "client.cpp").write_text(r"""#include <llvos/check.hpp>
#include <csignal>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
int main(int argc, char **argv) {
    if (std::getenv("IGNORE_CHILD")) std::signal(SIGCHLD, SIG_IGN);
    std::ifstream in(argv[2], std::ios::binary);
    std::string bytes(std::istreambuf_iterator<char>(in), {});
    auto original = llvos::checkBuffer(argv[1], bytes, {argv + 3, argv + argc});
    auto result = std::move(original);
    bytes.clear();
    if (result.accepted() != (result.exitCode() == 0)) return 21;
    std::cout << result.json();
    return result.exitCode();
}
""")
    invoke(cmake, "-S", cwd, "-B", "clients", f"-DCMAKE_PREFIX_PATH={prefix}")
    invoke(cmake, "--build", "clients", "--parallel", 2, limit=90)
    cli = prefix / "bin/llvos"
    good = prefix / "share/llvos/examples/llo1-reverse.llo"
    bad = cwd / "double-wait.llo"
    bad.write_text(good.read_text().replace("wait %t", "wait %t\n  wait %t"))
    ordinary = cwd / "plain.ll"
    ordinary.write_text("define i32 @main() { ret i32 0 }\n")
    flags = ["--llvos-arg=data=[3,5,7]"]
    for src, args, success in [(bad, [], False), (good, [], True), (good, flags, True),
                               (good, flags + flags, False), (ordinary, [], True)]:
        reference, _ = invoke(cli, "--check", src, "--json", *args, success=success)
        for name in ("check-file", "check-buffer"):
            for opts in [[], ["env", "IGNORE_CHILD=1"]]:
                out, err = invoke(*opts, cwd / "clients" / name, cli, src, *args,
                                  success=success, expected_exit=int(not success))
                check(not err and out == reference, (name, out, err, reference))
    broken = cwd / "truncated-checker"
    broken.write_text("""#!/bin/sh
echo '{"diagnostics":[],"status":"accepted",'
""")
    broken.chmod(0o700)
    invoke("env", "IGNORE_CHILD=1", cwd / "clients/check-file", broken, good,
           success=False, expected_exit=16)
    return good, bad


def language_server(cwd, prefix, env, invoke, good, bad):
    uri = "untitled:編集.llo"
    document = dict(uri=uri, languageId="llvos", version=1, text=bad.read_text())
    events = [
        dict(id=1, method="initialize", params=dict(capabilities={})),
        dict(method="initialized", params={}),
        dict(method="textDocument/didOpen", params=dict(textDocument=document)),
        dict(method="textDocument/didChange", params=dict(textDocument=dict(uri=uri, version=2),
                                                          contentChanges=[dict(text=good.read_text())])),
        dict(method="textDocument/didSave", params=dict(textDocument=dict(uri=uri))),
        dict(method="textDocument/didClose", params=dict(textDocument=dict(uri=uri))),
        dict(id=2, method="shutdown"), dict(method="exit")
    ]
    payload = bytearray()
    for message in events:
        body = json.dumps(dict(jsonrpc="2.0", **message), ensure_ascii=False).encode()
        payload.extend(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
    def session(*args):
        out = subprocess.run([prefix / "bin/llvos-lsp", *args], input=payload, capture_output=True,
                             check=True, cwd=cwd, env=env, timeout=45)
        data = out.stdout
        messages = []
        while data:
            header, data = data.split(b"\r\n\r\n", 1)
            size = int(header.split(b":", 1)[1])
            messages.append(json.loads(data[:size]))
            data = data[size:]
        return messages

    messages = session()
    init, opened, changed, saved, closed, shutdown = messages
    check(init["result"]["capabilities"]["textDocumentSync"]["change"] == 1 and
          shutdown["result"] is None, messages)
    ref = json.loads(invoke("llvos", "--check", bad, "--json", success=False)[0])
    published = opened["params"]["diagnostics"]
    check([d["data"] for d in published] == ref["diagnostics"], messages)
    for item in published:
        check(item["range"]["start"]["line"] == item["data"]["line"] - 1 and
              item["code"] == item["data"]["code"] and item["data"]["suggestion"] in item["message"], item)
    for msg in [changed, saved, closed]:
        check(msg["params"]["diagnostics"] == [] and msg["params"]["uri"] == uri, msg)
    checker = cwd / "bad-checker"
    for report in [[], None, 42, "ok", {"version": 1, "diagnostics": None},
                   {"version": 1, "diagnostics": [None]}, {"version": 1, "diagnostics": [{}]},
                   {"version": 1, "diagnostics": [dict(message="bad", code="x", names=[1])]}]:
        checker.write_text("#!/bin/sh\ncat >/dev/null\necho '" + json.dumps(report) + "'\n")
        checker.chmod(0o700)
        replies = session("--llvos", checker)
        check(len(replies) == 6 and replies[-1]["result"] is None, replies)
        for msg in replies[1:4]:
            check(msg["method"] == "textDocument/publishDiagnostics" and
                  msg["params"]["diagnostics"][0]["code"] == "checker-error", msg)


def plugin(cwd, prefix, llvm, invoke):
    plugin = prefix / "lib/llvos/LLVOSPass.so"
    opt = llvm / "opt"
    src = prefix / "share/llvos/examples/llo1-step.llo"
    apply = [opt, f"-load-pass-plugin={plugin}", "-passes=llvos-kernels,verify"]
    rank = cwd / "specialized.ll"
    ir = invoke("llvos", "--emit-llvm", src, 3, 0)[0]
    rank.write_text(ir)
    before = invoke(opt, "-passes=verify", rank, "-S", "-o", "-")[0]
    after = invoke(*apply, rank, "-S", "-o", "-")[0]
    symbol = json.loads(invoke("llvos", "--inspect", src, 3, 0, "--json")[0])["symbol"]
    version = invoke(llvm / "llvm-config", "--version")[0].strip()

    def entry(text):
        return re.search(r"define i32 @" + re.escape(symbol) + r".*?\n}", text, re.S)[0]

    check(entry(before) == entry(after) and before != after, "kernel pass changed control or did no work")
    for invalid in [ir.replace(symbol, symbol + "_invalid"),
                    ir.replace('"llvos.lowered"', ''), invoke("llvos", "--emit-llo-ir", src)[0]]:
        rank.write_text(invalid)
        _, err = invoke(*apply, rank, "-disable-output", success=False)
        check("requires specialized rank IR" in err and symbol in err and version in err, err)
    for name in ["llo1-gather", "llo1-parts", "llo1-reduce"]:
        source = src.with_name(name + ".llo")
        ir = invoke("llvos", "--emit-llo-ir", source)[0]
        rank.write_text(ir)
        invoke(opt, "-passes=verify", rank, "-disable-output")


def rank_object(cwd, prefix, invoke):
    sample = prefix / "share/llvos/examples/llo1-step.llo"
    host = ("arm64-apple-macosx" if platform.system() == "Darwin" else
            "x86_64-unknown-linux-gnu" if platform.machine() == "x86_64" else "aarch64-unknown-linux-gnu")
    desc = json.loads(invoke("llvos", "--inspect", sample, 3, 1, "--json")[0])
    doctor = json.loads(invoke("llvos", "doctor", "--profile", "application", "--json")[0])
    version = next(x["detail"] for x in doctor["checks"] if x["name"] == "LLVM library")
    for triple, magic in [("arm64-apple-macosx", b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01"),
                          ("aarch64-unknown-linux-gnu", b"\x7fELF\x02"),
                          ("x86_64-unknown-linux-gnu", b"\x7fELF\x02")]:
        obj = cwd / f"{triple}.o"
        invoke("llvos", "--emit-object", sample, 3, 1, "--target", triple, "-o", obj)
        meta = json.loads(obj.with_suffix(".o.json").read_text())
        raw = obj.read_bytes()
        check(meta["llvm"] == version and raw.startswith(magic) and meta["target"].startswith(triple) and
              meta["bytes"] == len(raw) and meta["entry"] == desc["symbol"] and
              meta["entry"].encode() in raw, meta)
        if magic.startswith(b"\x7fELF"):
            check(int.from_bytes(raw[18:20], "little") == (183 if triple.startswith("aarch64") else 62), raw[:20])
        for key in ("generation", "runtime", "image", "trace", "rank", "size", "processes"):
            check(meta[key] == desc[key], (key, meta))
        if triple == host:
            sidecar = obj.with_suffix(".o.json")
            previous = sidecar.read_bytes()
            emit = ["llvos", "--emit-object", sample, 3, 2, "--target", triple, "-o", obj]
            if hasattr(os, "chflags"):
                # Exercise failures after the regular-file checks, including
                # rollback after the prior manifest has already been moved.
                for protected in [sidecar, obj]:
                    flags = protected.stat().st_flags
                    os.chflags(protected, flags | stat.UF_IMMUTABLE)
                    try:
                        invoke(*emit, success=False)
                    finally:
                        os.chflags(protected, flags)
                    check(obj.read_bytes() == raw and sidecar.read_bytes() == previous, protected)
            sidecar.unlink()
            sidecar.mkdir()
            invoke(*emit, success=False)
            check(obj.read_bytes() == raw and sidecar.is_dir(), obj)
            sidecar.rmdir()
            sidecar.write_bytes(previous)
            invoke(*emit)
            check(json.loads(sidecar.read_text())["rank"] == 2, sidecar)
            invoke("llvos", "--emit-object", sample, 3, 1, "--target", triple, "-o", obj)
            check(obj.read_bytes() == raw and sidecar.read_bytes() == previous, obj)
            check(not list(cwd.glob(".llvos-*")), cwd)
            exe = cwd / "test-entry"
            invoke("cc", "-std=c11", "-I", prefix / "include", Path(__file__).with_name("llo1_object.c"),
                   obj, "-o", exe)
            invoke(exe)
            indexed = cwd / "indexed.llo"
            indexed.write_text(sample.read_text().replace(
                "%v = add i64 %index, 1", "%old = load i64 %dst, %index\n  %v = add i64 %old, 1"))
            invoke("llvos", "--emit-object", indexed, 3, 1, "--target", triple, "-o", obj)
            invoke("cc", "-std=c11", "-DTEST_INDEX_READ", "-I", prefix / "include",
                   Path(__file__).with_name("llo1_object.c"), obj, "-o", exe)
            invoke(exe)


def exercise(cmake, cwd, prefix, llvm, mpi, env, invoke):
    good, bad = clients(cmake, cwd, prefix, invoke)
    language_server(cwd, prefix, env, invoke, good, bad)
    plugin(cwd, prefix, llvm, invoke)
    rank_object(cwd, prefix, invoke)
    print("Installed C, C++, LSP, object and opt clients passed", flush=True)
