# Checking LLVOS programs from other tools

Install the [native toolchain](../README.md#install-and-check-the-tools)
with its Runtime and SDK components. Keep the directory layout intact.
`llvos doctor --profile sdk --json` checks the tools, headers, library
and plugin. [Installation tests](../tests/sdk_clients.py) move the
installation before building and running clients.
The SDK check compares the MPI library's product banner with the configured
`mpiexec --version`. A recognized Open MPI versus MPICH/Hydra mismatch
fails the check. An unidentified site wrapper can pass the availability
check with an explicit "compatibility unverified" note. No job is started.

## C and C++ checkers

The [C header](../native/include/llvos/check.h) defines checking API
version 1. The static library uses the C runtime and POSIX process
facilities. Supply the explicit path to the matching `bin/llvos`. A
synchronous check runs that executable with `--check --json`. It never
starts MPI or executes the program being inspected. Each invocation
uses temporary files for input and output, allowing binary data and
reports larger than a pipe buffer. The checker inherits the caller's
environment and working directory.

The client supports `SIGCHLD` set to `SIG_IGN` or `SA_NOCLDWAIT` and leaves
the host process's signal settings alone. The checker runs with default
`SIGCHLD` handling for its own subprocesses. When the OS discards its exit
status, the client recovers the result from the matching CLI's complete
v1 report. Missing or truncated output in this case yields `NULL` and `EIO`.

```cmake
cmake_minimum_required(VERSION 3.24)
project(example LANGUAGES C CXX)
find_package(LLVOS CONFIG REQUIRED)
add_executable(check-file client.c)
target_link_libraries(check-file PRIVATE LLVOS::Check)
add_executable(check-buffer client.cpp)
target_compile_features(check-buffer PRIVATE cxx_std_17)
target_link_libraries(check-buffer PRIVATE LLVOS::Check)
```

Save the following as `client.c` next to `CMakeLists.txt`.

```c
#include <llvos/check.h>
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc != 3 || llvos_check_api_version() != LLVOS_CHECK_API_VERSION)
        return 2;
    llvos_check_result *r = llvos_check_file(argv[1], argv[2], 0, NULL);
    if (!r) { perror("llvos_check_file"); return 2; }
    fwrite(llvos_check_json(r), 1, llvos_check_json_size(r), stdout);
    int status = llvos_check_exit_code(r);
    llvos_check_dispose(r);
    return status;
}
```

For a buffer, call `llvos_check_buffer(executable, bytes, length, argc, args)`.
Inputs are borrowed for the duration of the call. Zero arguments request
a structural check. To supply values, pass one complete
`--llvos-arg=NAME=VALUE` string per input. Use the declared types and
[array and scalar formats](llo1-llvm.md#external-arrays).

* A non-null handle owns an immutable, NUL-terminated UTF-8 report.
  Its byte length excludes the terminator. Dispose of the handle once.
  `llvos_check_dispose(NULL)` is safe.
* Read the [version 1 report](diagnostics.md#version-1) to distinguish
  `accepted` (exit 0), `rejected` and `error` (exit 1). A null handle
  denotes an API, I/O or process failure. Read `errno` in that case.
* The [C++17 wrapper](../native/include/llvos/check.hpp) owns the handle,
  supports moves and throws `std::system_error` on a null result. A
  `json()` string view borrows the handle's memory.

Save this buffer example as `client.cpp`.

```cpp
#include <llvos/check.hpp>
#include <iostream>
#include <iterator>
#include <string>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    std::string src(std::istreambuf_iterator<char>(std::cin), {});
    auto report = llvos::checkBuffer(argv[1], src);
    std::cout << report.json();
    return report.exitCode();
}
```

With `prefix` set to the absolute SDK installation path, run these
commands from the client directory.

```sh
cmake -S . -B build -DCMAKE_PREFIX_PATH="$prefix"
cmake --build build
sample="$prefix/share/llvos/examples/llo1-reverse.llo"
build/check-file "$prefix/bin/llvos" "$sample"
build/check-buffer "$prefix/bin/llvos" < "$sample"
```

Both print the same unbound signature. The API currently performs
admission and diagnostics only.

## Language server

Configure a stdio language server for `*.llo` using
`$prefix/bin/llvos-lsp` and Python 3. The server uses its sibling
`llvos` by default. `--llvos /absolute/path/to/llvos` selects another
matching checker. Use full-document synchronization. Open, change
and save notifications check the latest buffer, including unsaved edits.
Close clears diagnostics. The server ignores old versions.

The diagnostic code and original JSON object travel in `code` and
`data`. The message includes any repair suggestion. Lines are zero-based
in the editor and one-based in the CLI. The server computes UTF-16
columns for the first named token found on the line or underlines the
non-indented line if no name matches. A location-free error points to
the first line. The server does structural checks, so unbound parameters
do not trigger spurious missing-value errors.

## LLVM pass plugin

Use stock `opt` from the same LLVM **23.1.7** build and C++ ABI used by
the SDK. The module exports `llvmGetPassPluginInfo`. LLVM checks its
plugin API version on load. The version string includes the LLVM release
and the generated rank entry name. Keep `LLVOSPass.so` beside its installed toolchain on
both macOS and Linux. Use a fresh directory for the example.

```sh
work=$(mktemp -d)
sample="$prefix/share/llvos/examples/llo1-step.llo"
plugin="$prefix/lib/llvos/LLVOSPass.so"
opt="$("$LLVM_CONFIG" --bindir)/opt"
"$prefix/bin/llvos" --emit-llvm "$sample" 2 0 > "$work/rank.ll"
"$opt" -load-pass-plugin="$plugin" -passes=llvos-kernels,verify \
  "$work/rank.ll" -S -o "$work/after.ll"
```

The [`llvos-kernels` pass](../native/PassPlugin.cpp) checks for the lowered
entry and runs InstCombine and SimplifyCFG on internal functions marked
`llvos.compute`. Calls within those functions must target another such
function or an LLVM intrinsic. The pass preserves the entry's callback
and wait order, then verifies the transformed module. Use the rank IR for
analysis or further compilation. For MPI execution, launch the original
source, an Image or an [embedded program](llo1-llvm.md#distribution-and-replay).
