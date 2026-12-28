#!/usr/bin/env bash
# Run one release check from a fresh checkout. Dependencies may live elsewhere.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
    native|proofs|vm) job=$1 ;;
    *) echo "Usage: bash scripts/ci.sh native|proofs|vm" >&2; exit 2 ;;
esac

fail() { echo "$*" >&2; exit 1; }
revision=$(git rev-parse --verify HEAD)
check_source() {
    local changes
    changes=$(git status --porcelain --untracked-files=normal)
    [[ -z "$changes" && "$(git rev-parse HEAD)" == "$revision" ]] || fail "Source checkout changed"
}
check_source
[[ "${GITHUB_SHA:-$revision}" == "$revision" ]] || fail "Checked out a different revision"
[[ -z "$(git ls-files -ci --exclude-from=.gitignore)" ]] || fail "Generated files are tracked"
for dir in .lake/build .lake/concept proofs/.lake/build build/native build/ci; do
    [[ ! -e "$dir" ]] || fail "Use a fresh checkout. Found $dir"
done
mkdir -p build/ci
printf '%s %s\n' "$job" "$revision" | tee build/ci/revision.txt
cmp lean-toolchain proofs/lean-toolchain
cmp lean-toolchain concept/lean-toolchain
version=$(lean --version)
pin=$(<lean-toolchain)
[[ "$version" == "Lean (version ${pin##*:v},"* ]] || fail "Expected $pin, found $version"
echo "$version"

reject_incompatible_mpi() {
    local wrapper="${INCOMPATIBLE_MPICC:?Set INCOMPATIBLE_MPICC to an incompatible MPI compiler}"
    local log=build/ci/rejected.log message
    local diagnostic='LLVOS requires exactly MPI standard 5\.0\. Found ([0-9]+\.[0-9]+) in '
    [[ -x "$wrapper" ]] || fail "Missing incompatible MPI compiler"
    if cmake -S . -B build/ci/rejected -DMPI_C_COMPILER="$wrapper" >"$log" 2>&1; then
        fail "CMake accepted the incompatible MPI"
    fi
    # FindMPI failures and unrelated build failures must never count as a veto.
    message=$(tr -s '[:space:]' ' ' < "$log")
    if [[ ! "$message" =~ $diagnostic ]]; then
        cat "$log" >&2
        fail "Missing MPI version diagnostic"
    fi
    [[ "${BASH_REMATCH[1]}" != 5.0 ]] || fail "Unexpected rejection of MPI standard 5.0"
    echo "CMake rejected MPI standard ${BASH_REMATCH[1]}"
}

native() {
    local mpi="${MPI_ROOT:-$PWD/build/deps/mpi}"
    local linking=shared
    lake build
    lake test
    python3 -B tests/diagnostics.py
    python3 -B tests/scaling.py
    reject_incompatible_mpi
    export PATH="$mpi/bin:$PATH"
    LLVM_CONFIG="${LLVM_CONFIG:-$(command -v llvm-config || command -v llvm-config-23)}"
    export LLVM_CONFIG
    echo "LLVM configuration $LLVM_CONFIG"
    "$LLVM_CONFIG" --version --bindir
    for tool in mpiexec mpicc mpicxx; do
        [[ -x "$mpi/bin/$tool" ]] || fail "Missing $mpi/bin/$tool"
    done
    "$mpi/bin/mpiexec" --version
    cmake -S . -B build/native -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=ON \
        -DLLVM_CONFIG="$LLVM_CONFIG" -DLLVOS_STATIC_LLVM="${LLVOS_STATIC_LLVM:-OFF}" \
        -DMPI_C_COMPILER="$mpi/bin/mpicc" -DMPIEXEC_EXECUTABLE="$mpi/bin/mpiexec"
    cmake --build build/native --parallel "${JOBS:-4}"
    ctest --test-dir build/native -V --no-tests=error --output-junit "$PWD/build/ci/ctest.xml"
    python3 -B scripts/check_ctest.py build/ci/ctest.xml
    python3 -B scripts/test_qualification.py
    bash concept/test.sh
    if [[ "${LLVOS_STATIC_LLVM:-OFF}" == ON ]]; then linking=static; fi
    python3 -B scripts/benchmark_toolchain.py --llvm "$("$LLVM_CONFIG" --bindir)" \
        --mpiexec "$mpi/bin/mpiexec" --revision "$revision" --linking "$linking" \
        > build/ci/toolchain-timing.json
    cat build/ci/toolchain-timing.json
}

proofs() {
    python3 -B proofs/test_check_axioms.py
    lake build LLVOS
    cd proofs
    export MATHLIB_NO_CACHE_ON_UPDATE=1
    # Fetch only the closure of the Mathlib imports in this project.
    local imports
    local -a modules
    imports=$(awk '$1=="public" && $2=="import" && $3~/^Mathlib\./ { printf "%s ", $3 }' FinSystemProofs.lean)
    [[ -n "$imports" ]] || fail "No Mathlib imports found"
    read -r -a modules <<< "$imports"
    lake exe cache get "${modules[@]}"
    lake build
    python3 -B check_axioms.py
    cd ..
}

vm() {
    # The guest logs, host identifiers and rank data stay on the trusted runner.
    umask 077
    local root="${LLVOS_VM_ROOT:-$HOME/.local/state/llvos/qualification}" name record
    [[ "$root" == /* ]] || fail "LLVOS_VM_ROOT must be absolute"
    mkdir -p "$root"
    root=$(cd "$root" && pwd -P)
    [[ "$root/" != "$(pwd -P)/"* ]] || fail "Keep VM evidence outside the checkout"
    export LLVOS_VM_ROOT="$root"
    name="$revision-${GITHUB_RUN_ID:-$(date -u +%Y%m%d-%H%M%S)}-${GITHUB_RUN_ATTEMPT:-1}"
    [[ "$name" =~ ^[A-Za-z0-9_-]+$ ]] || fail "Invalid run identifier"
    mkdir -p "$root/records"
    record="$root/records/$name"
    mkdir -m 700 "$record"
    cp build/ci/revision.txt "$record/"
    echo "Private VM run $name"
    {
        bash scripts/test-apple-mpi.sh "$name"
        python3 -B tests/multihost.py --replay "$root/runs/$name"
        COPYFILE_DISABLE=1 tar -czf "$record/capture.tar.gz" -C "$root/runs" "$name"
        (cd "$record" && shasum -a 256 capture.tar.gz > capture.tar.gz.sha256)
        python3 -B scripts/verify_vm.py "$root" "$name" >"$record/summary.json"
    } >"$record/qualification.log" 2>&1
}

"$job"
check_source
echo "Passed $job at $revision"
if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    printf 'Passed **%s** at %s\n' "$job" "$revision" >> "$GITHUB_STEP_SUMMARY"
fi
