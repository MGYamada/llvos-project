# LLVOS

LLVOS compiles distributed programs for CPUs with LLVM and MPI. Write a
[**LLO 1** program](docs/llo1-llvm.md) in a `.llo` file, check its control
flow and ownership in Lean, then run it on the available MPI ranks.
The runtime fixes the logical process count and placement at startup.
LLVM verifies the lowered IR and ORC LLJIT generates code for each rank.

## Try the Lean implementation

Install [elan](https://github.com/leanprover/elan) and LLVM 23.1.7.
The repository selects Lean 4.36.0. The root project has no external
Lean dependencies. The CLI uses `llvm-as` to verify the generated module.
Set `LLVM_CONFIG` to the matching `llvm-config` if needed.

```sh
lake build
lake test
export PATH="$PWD/.lake/build/bin:$PATH"
llvos --check examples/llo1-step.llo
llvos --run-ref examples/llo1-step.llo 3
```

The [first example](examples/llo1-step.llo) returns `4`. Each kernel
invocation computes one element. The entry waits for all four elements
to become visible, reads the last and releases its allocation.

```llvm
llo 1

define kernel @step(&mut [i64] %dst) {
  %v = add i64 %index, 1
  ret i64 %v
}

define llo @run() system 2 {
  %x = alloc i64 4
  %t = launch @step(%x)
  wait %t
  %r = load i64 %x, 3
  release %x
  ret i64 %r
}
```

`system 2` assigns the work to two logical processes. An entry can also
use the MPI size or an integer launch argument. No process creation,
placement or neighbor instructions are needed inside a kernel.

Use [checked LLVM intrinsics](docs/llo1-intrinsics.md) in entries, kernels
and scalar helpers. The [two-source wave example](examples/llo1-waves.llo)
uses `@llvm.sqrt.f64`, `@llvm.sin.f64` and `@llvm.cos.f64` directly.

## Build the native compiler and runtime

Use CMake 3.24 or later, C++17, LLVM 23.1.7 with
`llvm-config`, `llvm-as`, `llvm-dis`, `opt`, `lli` and `llc`, and an implementation
of **MPI standard 5.0**. CTest also uses Python 3.9 or later. The reference build uses MPICH 5.0.3. A product version
such as Open MPI 5.0.11 does not establish support for MPI standard 5.0.

The optional [bootstrap script](scripts/build-mpich.sh) downloads a pinned
MPICH archive, verifies its SHA-256 and builds a CPU installation under
`build/deps/mpi`. It needs the normal MPICH build tools, curl, make and tar.
Skip it if MPI 5.0 is already available. Keep the launcher, compiler wrapper,
headers and libraries from one installation.

```sh
bash scripts/build-mpich.sh
export PATH="$PWD/build/deps/mpi/bin:$PWD/.lake/build/bin:$PATH"
cmake -S . -B build/native -DCMAKE_BUILD_TYPE=Release \
  -DMPI_C_COMPILER="$(command -v mpicc)" \
  -DMPIEXEC_EXECUTABLE="$(command -v mpiexec)"
cmake --build build/native -j 4
```

If CMake is missing, a local build tool installation is sufficient. Run
`python3 -m venv build/deps/venv`, then
`build/deps/venv/bin/pip install cmake==3.31.6` and
`export PATH="$PWD/build/deps/venv/bin:$PATH"` before configuring.

If CMake cannot find the LLVM installation, add
`-DLLVM_CONFIG=/absolute/path/to/llvm-config` to the configure command.
Shared LLVM is the default. The [Linux ARM64 build](docs/multihost.md#build-and-replay)
uses `-DLLVOS_STATIC_LLVM=ON` with the LLVM component archives and system
libraries. GNU/Linux builds with GCC also need a shared `libc++abi.so.1`.
The native commands locate their own link settings. To select a different
build for the standalone Lean CLI, set `LLVOS_LINK_CONFIG` to the absolute
path of its `llvos.link`. Rebuild with CMake after changing the Lean or
native sources to keep the compiler and the embedded runtime in sync.

On the tested Apple Silicon host the embedded libfabric sockets provider
occasionally blocked during MPICH finalization. Select its TCP provider for
this configuration with `export FI_PROVIDER=tcp` before launching or testing.
Use the site's provider configuration on a cluster.

Set `-DBUILD_TESTING=OFF` to skip test clients and CTest registration.
Both configurations build the same compiler and CPU runtime.

## Run distributed programs with LLVOS

```sh
export PATH="$PWD/build/native/bin:$PATH"
mpiexec -n 3 llvos-lli examples/llo1-step.llo
mpiexec -n 3 llvos-lli --llvos-broadcast examples/llo1-reverse.llo \
  '--llvos-arg=data=[1,2,3,4]' --dump-arrays
llvos --emit-image examples/llo1-step.llo -o build/step.image
mpiexec -n 3 llvos-image build/step.image
llvos --embed-image build/step.image -o build/step
mpiexec -n 3 build/step
```

The [reverse kernel](examples/llo1-reverse.llo) reads the original array
through an exclusive borrow. It prints `data=[4,3,2,1]` after a successful
`wait`. Explore [ordered reductions](examples/llo1-reduce.llo),
[dynamic reads](examples/llo1-gather.llo),
[ownership across a loop](examples/llo1-carry.llo) and
[partial progress on failure](examples/llo1-wait.llo).

The [CPU and MPI guide](docs/llo1-llvm.md) covers these examples, the
[buffer API](native/include/llvos/llo1.h), separate compilation, launch
options, inspection, caching and Trace replay. The [version definitions](LLVOS/ABI.lean)
are shared by the checker and the generated native header.

## Use LLVM input and runtime control

LLO 1 uses LLVM syntax for scalar operations and adds distributed
instructions. Distributed programs start with `llo 1` and use the
`.llo` extension. Use `llvos-link` to include checked calculation
functions from ordinary LLVM IR or bitcode. Use `llvos --emit-llvm`
to inspect the resulting rank module.

For a standalone LLVM host program, the standard LLVM tools and the
`llvos-as`, `llvos-dis`, `llvos-opt` and `llvos-lli` wrappers accept
ordinary LLVM input. For example, run these commands without MPI.

```sh
echo 'define i32 @main() { ret i32 0 }' > build/hello.ll
llvos --check build/hello.ll
llvos-as build/hello.ll -o build/hello.bc
llvos-lli build/hello.bc
```

## Install and check the tools

```sh
(
  set -eu
  unset LLVOS_LINK_CONFIG LLVM_CONFIG
  work=$(mktemp -d)
  cmake --install build/native --prefix "$work/sdk"
  export PATH="$work/sdk/bin:$PATH"
  llvos doctor
  llvos "$work/sdk/share/llvos/examples/llo1-step.llo" -o "$work/job"
  mpiexec -n 3 "$work/job"
)
```

Move the whole prefix together. Keep the configured external toolchains
and libraries available, including MPI if built under `build/deps/mpi`.
Use `cmake --install build/native --prefix PREFIX --component Runtime`
to deploy just the runners and their supporting files.

## Verification and scope

Run `ctest --test-dir build/native --output-on-failure` for the full
suite, or add `-R '^llo1'` for the distributed language tests. The
[CI guide](docs/ci.md) explains the clean build and the separate proof
job. [Lean lemmas](LLVOS/LLO1/Sound.lean) cover selected properties of
loans, tickets, checked operations and staging. The [transfer model](LLVOS/LLO1/Transfer.lean)
covers the kernel read flags and source process for each slice element.
The [axiom audit](proofs/Audit.lean)
checks the listed declarations. The native compiler, LLVM, MPI and the
foreign function interface remain trusted. Use trusted programs and
dependencies.

The [SDK guide](docs/sdk.md) covers the C and C++ checking APIs, the
language server and the LLVM pass plugin. See [diagnostics](docs/diagnostics.md)
for the checker report and [multi-host testing](docs/multihost.md) for the
optional Linux VM checks.

## Scope and history

LLO 1 currently targets CPUs. The [GPU memory design](docs/distributed-gpu-memory.md)
and [standalone PTX experiment](notebooks/ptx-smoke-test.ipynb) document
earlier GPU research. The notebook uses artifacts from a pinned revision.

The previous compiler, runtime, examples and offline device commands
are available in the [v0.1.4 source tree](https://github.com/MGYamada/llvos-project/tree/c512bcd2efc8fc40765e31e9ea8f1e71a79c7096).
See the [release notes](docs/v0.1.4-release-notes.md) for that release.
Rebuild distributed programs from LLO 1 sources for the current toolchain.

## License

Copyright 2026 LLVOS Project Contributors

LLVOS is licensed under the [Apache License, Version 2.0](LICENSE).
See [NOTICE](NOTICE) for attribution.
