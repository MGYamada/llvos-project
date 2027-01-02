#!/usr/bin/env python3
"""Small stdio language server for LLVOS. Check the current buffer, never run it."""

import argparse
import json
from pathlib import Path
import subprocess
import sys


def receive():
    size = None
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            return None
        if line in (b"\r\n", b"\n"):
            break
        name, _, value = line.partition(b":")
        if name.lower() == b"content-length":
            size = int(value.strip())
    if size is None or size < 0:
        raise ValueError("invalid Content-Length")
    data = sys.stdin.buffer.read(size)
    if len(data) != size:
        raise EOFError("truncated LSP message")
    return json.loads(data)


def send(**message):
    body = json.dumps(dict(jsonrpc="2.0", **message), ensure_ascii=False).encode()
    sys.stdout.buffer.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
    sys.stdout.buffer.flush()


def diagnostic(item, lines):
    if (not isinstance(item, dict) or not isinstance(item.get("code"), str) or
            not isinstance(item.get("message"), str) or
            (item.get("line") is not None and type(item["line"]) is not int) or
            not isinstance(item.get("names", []), list) or
            not all(isinstance(name, str) for name in item.get("names", [])) or
            not isinstance(item.get("suggestion", ""), str)):
        raise ValueError("malformed checker diagnostic")
    row = max(0, min((item.get("line") or 1) - 1, len(lines) - 1))
    line = lines[row].rstrip("\r")
    start = len(line) - len(line.lstrip())
    stop = len(line)
    for name in item.get("names", []):
        if name and name in line:
            start = line.index(name)
            stop = start + len(name)
            break

    def position(i):
        return dict(line=row, character=len(line[:i].encode("utf-16-le")) // 2)

    message = item["message"]
    hint = item.get("suggestion")
    if hint and hint not in message:
        message += "\n" + hint
    return dict(range=dict(start=position(start), end=position(stop)), severity=1,
                code=item["code"], source="llvos", message=message, data=item)


def check(tool, text):
    lines = text.split("\n")
    try:
        proc = subprocess.run([tool, "--check", "-", "--json"], input=text.encode(),
                              capture_output=True, timeout=60)
        report = json.loads(proc.stdout)
        if (proc.returncode not in (0, 1) or not isinstance(report, dict) or
                report.get("version") != 1 or not isinstance(report.get("diagnostics"), list)):
            raise ValueError("unsupported checker or diagnostic version")
        return [diagnostic(item, lines) for item in report["diagnostics"]]
    except (OSError, ValueError, subprocess.TimeoutExpired, RecursionError) as error:
        item = dict(code="checker-error", message=f"Cannot check with {tool}. {error}")
        return [diagnostic(item, lines)]


def serve(tool):
    documents = {}
    shutdown = False
    while True:
        request = receive()
        if request is None:
            return 0 if shutdown else 1
        method = request.get("method")
        if method == "exit":
            return 0 if shutdown else 1
        if shutdown:
            if "id" in request:
                send(id=request["id"], error=dict(code=-32600, message="Server has shut down"))
            continue
        if method == "initialize":
            send(id=request["id"], result=dict(
                capabilities=dict(textDocumentSync=dict(openClose=True, change=1, save=True),
                                  positionEncoding="utf-16"), serverInfo=dict(name="llvos-lsp", version="1")))
        elif method == "shutdown":
            shutdown = True
            send(id=request["id"], result=None)
        elif method in ("textDocument/didOpen", "textDocument/didChange", "textDocument/didSave",
                        "textDocument/didClose"):
            params = request["params"]
            doc = params["textDocument"]
            uri = doc["uri"]
            if method == "textDocument/didClose":
                documents.pop(uri, None)
                result = dict(uri=uri, diagnostics=[])
            else:
                if method == "textDocument/didOpen":
                    documents[uri] = doc["version"], doc["text"]
                elif uri not in documents:
                    continue
                elif method == "textDocument/didChange":
                    changes = params["contentChanges"]
                    if doc["version"] <= documents[uri][0] or not changes or "range" in changes[-1]:
                        continue
                    documents[uri] = doc["version"], changes[-1]["text"]
                version, text = documents[uri]
                result = dict(uri=uri, version=version, diagnostics=check(tool, text))
            send(method="textDocument/publishDiagnostics", params=result)
        elif "id" in request:
            send(id=request["id"], error=dict(code=-32601, message="Unsupported LSP method"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", action="version", version="llvos-lsp 1")
    parser.add_argument("--llvos", type=Path, default=Path(__file__).resolve().with_name("llvos"))
    args = parser.parse_args()
    try:
        sys.exit(serve(args.llvos))
    except (EOFError, ValueError, KeyError, TypeError) as error:
        sys.exit(f"llvos-lsp: {error}")
