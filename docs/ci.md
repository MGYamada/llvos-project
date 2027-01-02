# Reproducing the release checks

[Single-host CI](../.github/workflows/ci.yml) runs on pushes, pull requests
and manual dispatch. The two jobs use independent checkouts on
[GitHub-hosted ARM64 runners](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
with a Debian trixie image pinned by digest. Neither job uses the Apple
container service. [Checkout](https://github.com/actions/checkout/commit/de0fac2e4500dabe0009e67214ff5f5447ce83dd)
is pinned by commit and leaves no repository credential for the build.

Each [job driver](../scripts/ci.sh) checks `HEAD` against `GITHUB_SHA` when set,
prints the full revision and writes `build/ci/revision.txt`. It rejects a dirty
checkout, tracked files matching the project ignore rules, existing project
builds and disagreement between the three Lean toolchain files. It checks
the source tree again after the tests. Use **one fresh clone per job**.
A local clone includes committed changes only.

## Native

Use Lean 4.36.0, CMake 3.24 or newer, Python 3.9 or newer, LLVM 23.1.7 and
a C++17 compiler. The [ARM64 installer](../scripts/arm64-tools.sh) checks SHA-256
for the Lean and LLVM releases. CI builds [MPICH 5.0.3](../scripts/build-mpich.sh)
from a verified archive and also installs Debian Open MPI. To reuse installed
dependencies locally, run from the repository root. The paths below assume
the project MPICH build and Homebrew LLVM and Open MPI on Apple Silicon.

```sh
src=$PWD
dest=$(mktemp -d)
git clone --no-local "$src" "$dest/native"
cd "$dest/native"
MPI_ROOT="$src/build/deps/mpi" INCOMPATIBLE_MPICC=/opt/homebrew/bin/mpicc \
  LLVM_CONFIG=/opt/homebrew/opt/llvm/bin/llvm-config FI_PROVIDER=tcp \
  bash scripts/ci.sh native
```

* `lake build`, `lake test` and [`python3 -B tests/diagnostics.py`](../tests/diagnostics.py)
  run before the CMake build. The CLI tests cover checker codes, source
  lines, repair suggestions and exit status without MPI. The
  [scaling test](../tests/scaling.py) checks 20,000 and 40,000 scalar
  instructions, the location of an invalid second wait, thousands of pending
  reductions waited in reverse order and entry loops of 8,000 and 24,000
  iterations.
  To compare median times
  locally, run `python3 -B tests/scaling.py 3` on an idle machine.
* `INCOMPATIBLE_MPICC` must report a different MPI **standard** version.
  Only the project's exact-version diagnostic counts as a successful
  rejection. Missing headers and unrelated CMake errors fail the job.
* The positive build uses `mpicc`, `mpicxx` and `mpiexec` from `MPI_ROOT`,
  defaulting to `build/deps/mpi`. CI uses `LLVOS_STATIC_LLVM=ON` for
  both the launcher and the [concept regression](../concept/test.sh).
* [CTest](../CMakeLists.txt) runs all suites in the
  [required inventory](../scripts/check_ctest.py). The LLO 1 cases compare
  the Lean reference runner and LLVM execution across ranks. They cover
  [ownership](../tests/llo1_ownership.py), [numeric operations](../tests/llo1_numeric.py),
  [reductions](../tests/llo1_reduce.py), [Images, Trace and cache](../tests/llo1_distribution.py),
  [direct MPI input and LLVM libraries](../tests/llo1_source.py),
  [LLVM reader and host parity](../tests/llvm_input.py), [command identity and PATH isolation](../tests/llvm_cli.py),
  [SDK and runtime installation](../tests/installation.py) and
  [installed C/C++, LSP and LLVM plugin clients](../tests/sdk_clients.py).
  CMake separately registers the [v0.1.4 regression model](../tests/model/CMakeLists.txt).
  Its tests include
  [distributed bitcode interoperability, optimizer stdin and output preservation](../tests/distributed_bitcode.py),
  [JIT execution, automatic startup timeouts and coordinated input refusals](../tests/lli_distributed.py),
  [boot parameters, bit-exact block sums and replay at multiple sizes](../tests/boot_args.py),
  [slice ownership, matrix and tensor elements, iterative solves and coordinated kernel failures](../tests/slices.py),
  [source annotations, rank predictions and observed JIT inlining](../tests/inspection.py),
  [separate worker modules](../tests/link_workers.py),
  [typed boot arguments](../tests/parameters.py),
  [JIT policies](../tests/policies.py), [ORC cache integrity and reuse](../tests/jit_cache.py),
  [cross objects and offline PTX and Tile IR](../tests/targets.py),
  [projected device loans and event replay](../tests/device_plan.py),
  [Clang worker import, 120 generated integer graphs and ABI 7 replay](../tests/llvm_worker.py),
  [control flow, loan transfers, choices and replay](../tests/control.py),
  [placement and resource admission](../tests/launch.py),
  [stack use](../tests/shards.py), [stdout failures](../tests/stdout.py),
  [ordered Cartesian exchange](../tests/grid.py), [pointwise sums](../tests/field_add.py),
  [floating-point loops, square roots, exchange and ordered reduction](../tests/floating.py),
  [Life](../tests/life.py), [shard operations](../tests/shard_ops.py) and
  [Jacobi halos, separate neighbors and in-place leapfrog](../tests/stencil.py). The [same check](../scripts/check_ctest.py)
  reads host and guest CTest XML and rejects missing, duplicate, failed
  or skipped tests. The worker suite checks [ARM64 IR at `-O0` and `-O2`](../tests/fixtures/clang/)
  against a compiled C reference, replays one producer's traces with the
  other producer's bitcode and checks fresh IR when `clang` is installed
  next to `llvm-as`. The native suite replays the [v0.1.0 capture](../tests/fixtures/v0.1.0/)
  with all three trace families. The floating-point suite replays the
  [v0.1.1 capture](../tests/fixtures/v0.1.1/) and checks intermediate
  fields and both binary64 sums. The [ABI 7 capture](../tests/fixtures/abi7/)
  tests offline replay and rejection at startup. The
  [choice probe](../tests/control_probe.c) holds back one receipt until
  both uninvolved ranks have reached finalization.
  [Synthetic tests](../scripts/test_qualification.py)
  exercise this check, private archive comparison and binary identity. The
  [lifetime probe](../tests/lifetime_probe.c) changes just rank 1's
  `MPI_Get_version` reply to 5.1 in a two-rank MPI 5.0 job.
  The [test](../tests/lifetime_profile.py) requires a collective veto,
  exit 2, empty program output, no lifetime trace and one successful
  `MPI_Finalize` per rank. The interposer is linked only into test binaries.
* `bash concept/test.sh` links and runs the original JIT example at 1, 2
  and 3 ranks. If Lean lacks LLVM output, `leanc` emits the worker bitcode
  from Lean-generated C.

## Toolchain measurements

The native job records `build/ci/toolchain-timing.json` and prints it
in the job log. The Linux builder records `builds/NAME/toolchain-timing.json`
under the private VM root. Its revision field is the SHA-256 of the
source archive, checked against the tracked files at the recorded Git
revision. No latency threshold is used. To repeat on a shared LLVM build,
with `LLVM_CONFIG` set to the matching `llvm-config`, run

```sh
python3 -B scripts/benchmark_toolchain.py --llvm "$("$LLVM_CONFIG" --bindir)" \
  --mpiexec "$(command -v mpiexec)" --revision "$(git rev-parse HEAD)" \
  --linking shared > build/native/toolchain-timing.json
```

The [benchmark](../scripts/benchmark_toolchain.py) checks a host module
with both LLVM and the LLVOS wrappers. It compares the [step program](../examples/llo1-step.llo)
on three ranks against the Lean result. The runs cover direct source
execution in both input modes, a standalone Image at O0 and O2, a binary
linked from source, an embedded Image and the O2 Image with a private ORC
cache. The cached series requires a miss on each rank before recording
five hits per rank. Pass `--baseline /path/to/step` to compare an earlier
executable built from the same program.

Wall time includes dispatch, MPI startup and shutdown. Each rank reports
input and broadcast time, admission and execution. Admission includes
specialization, binding, JIT and collective readiness. JIT details include
lookup, compilation or loading, and storage. MPI initialization has a
separate timer. Avoid adding overlapping phases or summing the times
of concurrently executing ranks.

The v0.1.x jobs run on CPU only. They never enumerate GPUs or initialize
CUDA. [Optional offline assembly](device-codegen.md#offline-assembly)
and [A100 release qualification](https://github.com/MGYamada/llvos-project/issues/42)
are separate. The latter is required for v0.2.0.

## Proofs

```sh
dest=$(mktemp -d)
git clone --no-local . "$dest/proofs"
cd "$dest/proofs"
bash scripts/ci.sh proofs
```

The job builds `LLVOS` itself. It uses the
[pinned Mathlib project](../proofs/lake-manifest.json), requests the cache
for the imports in [FinSystemProofs](../proofs/FinSystemProofs.lean) and runs
`lake build` in `proofs/`. The first run needs network access for dependencies.

[The audit](../proofs/check_axioms.py) runs Lean with JSON diagnostics and
warnings as errors. Keep one fully qualified `#print axioms` declaration
per line in [Audit.lean](../proofs/Audit.lean). Each command must receive
exactly one matching report at its source line, in any output order.
The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
The check covers the explicit list. Add new release theorems to that list.
Run `python3 -B proofs/test_check_axioms.py` to test the rejection cases
without downloading Mathlib.

## Private VM qualification

Use a trusted Apple Silicon Mac with the [two-guest prerequisites](multihost.md#build-and-replay)
and a running Apple container service. Suite 8 also uses LLVM 23.1.7 on
the Mac to check and replay imported workers. Set `LLVM_CONFIG` if
the [reader](control.md#ordinary-modules) cannot find it. From a fresh clone, run
`bash scripts/ci.sh vm`. The job runs the Linux tests, captures cross-host
MPI executions and replays them offline. The printed run name contains
the full revision and a timestamp or workflow run ID and attempt.

`LLVOS_VM_ROOT` defaults to `$HOME/.local/state/llvos/qualification`.
Choose an absolute path outside the checkout on persistent private storage.
For run `NAME`, keep `records/NAME/`, `builds/NAME/` and `runs/NAME/` together.
They contain the revision, private logs, a compressed capture and SHA-256,
guest build records, binary hashes, placement, rank files and replay
results. The probes create owner-only files. The job checks the permissions
of each rank file after copying it from a guest, before archiving the run.
Failed attempts retain their diagnostic logs. No raw capture or
guest log is uploaded. Recheck a retained run with `lake build llvos` and
`python3 -B tests/multihost.py --replay "$LLVOS_VM_ROOT/runs/NAME"`.

After offline replay, [verify_vm.py](../scripts/verify_vm.py) checks
the builder's source archive against the tracked inputs, compares the
worker's MPI library and proxy to the observed hashes on both guests and
compares every private capture byte with the archive. It also checks
permissions and rejects missing or repeated archive files. Its private
`records/NAME/summary.json` includes the exact revision, test and outcome
counts, kernel and toolchain versions, provider settings and hashes.
An exit status of zero from `scripts/ci.sh vm` is required. From the same
clean revision, recheck the retained evidence with
`python3 -B scripts/verify_vm.py "$LLVOS_VM_ROOT" NAME`.

The separate [manual workflow](../.github/workflows/qualify-vm.yml) is for
a trusted **private** mirror on `main`. Use a dedicated `llvos-vm` runner and
restrict access to the `vm-qualification` environment. Keep self-hosted
runners off the public repository, following
[GitHub's runner guidance](https://docs.github.com/en/actions/reference/security/secure-use#hardening-for-self-hosted-runners).
For [v0.1.4](v0.1.4-release-notes.md#upgrade-and-verification), run the
[104-job suite 8 campaign](multihost.md#distributed-input-delivery) and
offline replay on the same revision as the single-host jobs. The campaign
includes separate worker linking, typed inputs, ORC cache checks and
CPU runs with a shifting Window boundary, ordered gradients and slice kernels.
[v0.1.3](v0.1.3-release-notes.md#upgrade-and-verification)
used the 87-job suite 5 campaign. [v0.1.2](v0.1.2-release-notes.md#upgrade-and-verification)
used the [82-job suite 4 campaign](multihost.md#candidate-campaign).
Earlier captures remain useful for replay testing.
