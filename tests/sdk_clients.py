"""Installed C, C++, LSP and opt clients of the same admission contract."""

import json
from pathlib import Path
import re
import subprocess

from native import ROOT, check, rows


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
#include <stdio.h>
#include <string.h>
int main(int argc, char **argv) {
    if (llvos_check_api_version() != LLVOS_CHECK_API_VERSION) return 11;
    llvos_check_dispose(NULL);
    if (llvos_check_file(NULL, argv[2], 0, NULL) || errno != EINVAL) return 12;
    if (llvos_check_buffer(argv[1], NULL, 1, 0, NULL) || errno != EINVAL) return 13;
    const char *bad[] = {"--run-ref"};
    if (llvos_check_file(argv[1], argv[2], 1, bad) || errno != EINVAL) return 14;
    if (llvos_check_file("/missing/llvos", argv[2], 0, NULL) || errno != ENOENT) return 15;
    llvos_check_result *r = llvos_check_file(argv[1], argv[2], argc - 3, (const char *const *)(argv + 3));
    if (!r) { perror("llvos_check_file"); return 16; }
    if (strlen(llvos_check_json(r)) != llvos_check_json_size(r)) return 17;
    fwrite(llvos_check_json(r), 1, llvos_check_json_size(r), stdout);
    int status = llvos_check_exit_code(r);
    llvos_check_dispose(r);
    return status;
}
""")
    (cwd / "client.cpp").write_text(r"""#include <llvos/check.hpp>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
int main(int argc, char **argv) {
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
    good = prefix / "share/llvos/examples/parameters.llo"
    bad = ROOT / "tests/invalid/partial-cotangent.llo"
    flags = ["--llvos-arg=N=2", "--llvos-arg=M=5", "--llvos-arg=seed=4", "--llvos-arg=enabled=1"]
    job = cwd / "compiler output.bc"
    invoke("llvos-as", good, "-o", job)
    for src, args, success in [(bad, [], False), (good, [], True), (job, flags, True), (job, flags[:-1], False)]:
        reference, _ = invoke(cli, "--check", src, "--json", *args, success=success)
        for name in ("check-file", "check-buffer"):
            out, err = invoke(cwd / "clients" / name, cli, src, *args, success=success, expected_exit=int(not success))
            check(not err and out == reference, (name, out, err, reference))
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
    out = subprocess.run([prefix / "bin/llvos-lsp"], input=payload, capture_output=True, check=True,
                         cwd=cwd, env=env, timeout=45)
    data = out.stdout
    messages = []
    while data:
        header, data = data.split(b"\r\n\r\n", 1)
        size = int(header.split(b":", 1)[1])
        messages.append(json.loads(data[:size]))
        data = data[size:]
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


def plugin(cwd, prefix, llvm, mpi, env, invoke):
    plugin = prefix / "lib/llvos/LLVOSPass.so"
    opt = llvm / "opt"
    src, bc, converted = ROOT / "examples/llvm-worker.llo", cwd / "pass.bc", cwd / "pass-o2.bc"
    invoke("llvos-as", src, "-o", bc)
    apply = [opt, f"-load-pass-plugin={plugin}"]
    invoke(*apply, "-passes=llvos-jit-o2,verify", bc, "-o", converted)
    report = json.loads(invoke("llvos", "--inspect", converted, "--json")[0])
    check(report["policy"] == "O2", report)
    capture = cwd / "pass replay"
    capture.mkdir()
    mode = dict(env, LLVOS_TRACE="1")
    for key in ("PROTOCOL", "WINDOW", "LIFETIME"):
        mode[f"LLVOS_{key}_TRACE"] = str(capture)
    out, trace = invoke(mpi, "-n", 3, "llvos-lli", "--llvos-broadcast", converted, env=mode)
    check(rows(out) == rows(invoke("llvos", "--run-ref", src, 3)[0]) and trace.count("policy=O2") == 3, trace)
    invoke("llvos", "--check-traces", src, 3, capture, "--lifetime")
    rank = cwd / "specialized.ll"
    ir = invoke("llvos", "--emit-llvm", src, 3, 0)[0]
    rank.write_text(ir)
    before = invoke(opt, "-passes=verify", rank, "-S", "-o", "-")[0]
    after = invoke(*apply, "-passes=llvos-kernels,verify", rank, "-S", "-o", "-")[0]

    def entry(text):
        return re.search(r"define i64 @llvos_entry_v1_1.*?\n}", text, re.S)[0]

    check(entry(before) == entry(after) and before != after, "kernel pass changed control or did no work")
    for path, stage in [(rank, "llvos-jit-o2"), (bc, "llvos-kernels")]:
        _, err = invoke(*apply, f"-passes={stage}", path, "-disable-output", success=False)
        check("requires" in err and stage in err, err)
    matrix_ir = invoke("llvos", "--emit-llvm", ROOT / "examples/matmul.llo", 3, 1)[0]
    rank.write_text(matrix_ir)
    optimized = invoke(*apply, "-passes=llvos-kernels,verify", rank, "-S", "-o", "-")[0]
    check("define internal void @slice" in optimized and "define i64 @llvos_entry_v1_1" in optimized, optimized[-750:])
    for old, new in [('!"65537"', '!"11"'), ('!"23.1.7"', '!"99.0.1"')]:
        rank.write_text(ir.replace(old, new))
        _, err = invoke(*apply, "-passes=llvos-kernels", rank, "-disable-output", success=False)
        check("expected rank ABI 65537 and LLVM 23.1.7" in err, err)
    malformed = invoke(llvm / "llvm-dis", bc, "-o", "-")[0].replace("|IMAGE|1|1|0|", "|IMAGE|1|1|9|")
    rank.write_text(malformed)
    _, err = invoke(*apply, "-passes=llvos-jit-o2", rank, "-disable-output", success=False)
    check("unknown JIT policy" in err, err)


def exercise(cmake, cwd, prefix, llvm, mpi, env, invoke):
    good, bad = clients(cmake, cwd, prefix, invoke)
    language_server(cwd, prefix, env, invoke, good, bad)
    plugin(cwd, prefix, llvm, mpi, env, invoke)
    print("Installed C, C++, LSP and opt clients passed", flush=True)
