#!/usr/bin/env bash
# Opt-in CPU qualification with two fresh Linux/arm64 kernels on one Mac.
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
name="${1:-run-$(date -u +%Y%m%d-%H%M%S)}"
root="${LLVOS_VM_ROOT:-$PWD/build/multihost}"
cache="$root/downloads"
setup="$root/builds/$name"
[[ $# -le 1 && "$name" =~ ^[A-Za-z0-9][A-Za-z0-9_-]*$ && ! -e "$root/runs/$name" ]] ||
    { echo "Use a fresh run name" >&2; exit 2; }
container system status
mkdir -p "$cache" "$root/builds"
mkdir -m 700 "$setup"
lake build llvos llvos_model_tests
.lake/build/bin/llvos --check examples/llo1-step.llo
# The archived VM suite still exercises the previous source model.
.lake/build/bin/llvos_model_tests --check examples/llvm-worker.llo
.lake/build/bin/llvos_model_tests --check examples/profile.llo --llvos-arg=N=512

bash scripts/arm64-tools.sh fetch "$cache" native

image=docker.io/library/debian:trixie-slim
digest=faa19aad47c2bab02ff384beff2e98af8a452d6a089015a639b502e123d48979
if ! container image inspect "$image" 2>/dev/null | python3 -c \
    'import json,sys; s=sys.stdin.read(); sys.exit(not s or json.loads(s)[0]["id"] != sys.argv[1])' "$digest"
then
    image="docker.io/library/debian@sha256:$digest"
    container image pull "$image"
fi
COPYFILE_DISABLE=1 tar --no-xattrs -czf "$setup/project.tar.gz" \
    CMakeLists.txt LICENSE NOTICE lean-toolchain lakefile.toml lake-manifest.json FinSystem FinSystem.lean \
    CoTangent CoTangent.lean LLVOS LLVOS.lean Main.lean Tests.lean scripts native tests examples concept

a="llvos-a-$$"
b="llvos-b-$$"
started=""
cleanup() {
    if [[ -n "$started" ]]; then
        # Only the instances created by this invocation are disposable.
        for guest in $started; do container stop "$guest" || true; done
    fi
}
trap cleanup EXIT
# Keep /tmp on the root disk. Apple container cp uses it for transfers
# and cannot see files written to a guest-only tmpfs mount.
builder=(--memory 7G)
if [[ "${LLVOS_VM_TMPFS:-0}" == 1 ]]; then
    builder=(--memory 12G --tmpfs /opt --tmpfs /testwork)
fi
echo "Builder ${builder[*]}"
container run --rm --detach --name "$a" --cpus 5 "${builder[@]}" --shm-size 384M \
    --mount "type=bind,source=$cache,target=/archives,readonly" \
    --progress none "$image" sleep infinity
started="$a"
container run --rm --detach --name "$b" --cpus 3 --memory 3G --shm-size 384M \
    --progress none "$image" sleep infinity
started="$a $b"
container cp "$setup/project.tar.gz" "$a:/tmp/project.tar.gz"
container exec "$a" mkdir -p /opt/llvos/build/deps
mpich="mpich-5.0.3.tar.gz"
if [[ -f "build/deps/$mpich" ]]; then
    container cp "build/deps/$mpich" "$a:/tmp/$mpich"
    container exec "$a" mv "/tmp/$mpich" "/opt/llvos/build/deps/$mpich"
fi

# Hydra forwards stdin to rank zero. Read the entire script before invoking
# any launcher so a test cannot consume subsequent setup commands.
run_setup() {
    local guest="$1" script="$2"
    cat > "$script"
    container cp "$script" "$guest:/tmp/llvos-setup.sh"
    container exec "$guest" bash -eu -o pipefail /tmp/llvos-setup.sh </dev/null
}

echo "Building the launcher and running Linux tests in $a. Log in $setup/build.log"
run_setup "$a" "$setup/build.sh" >"$setup/build.log" 2>&1 <<'GUEST'
export DEBIAN_FRONTEND=noninteractive LEAN_NUM_THREADS=3
apt-get update
apt-get install -y --no-install-recommends build-essential cmake pkg-config python3 curl \
    zstd ca-certificates libxml2-dev libtinfo6 libffi8 libedit2 libz3-4 zlib1g-dev libzstd-dev libc++abi1-19
cd /opt/llvos
tar -xzf /tmp/project.tar.gz
bash scripts/arm64-tools.sh install /archives native
JOBS=5 bash scripts/build-mpich.sh
(cd build/deps/mpi && tar -czf /tmp/mpi.tar.gz bin/hydra_pmi_proxy lib/libmpi.so*)
test -s /tmp/mpi.tar.gz
export PATH="$PWD/build/deps/mpi/bin:/opt/lean/bin:$PATH"
cmake -S . -B build/native -DCMAKE_BUILD_TYPE=Release -DLLVOS_STATIC_LLVM=ON \
    -DLLVM_CONFIG=/opt/llvm/bin/llvm-config -DMPI_C_COMPILER="$(command -v mpicc)" \
    -DMPIEXEC_EXECUTABLE="$(command -v mpiexec)"
cmake --build build/native -j 4
# Large, short-lived statically linked test executables would otherwise
# grow the guest's sparse root disk even after their directories are gone.
if [[ -d /testwork ]]; then export TMPDIR=/testwork; fi
export FI_PROVIDER=tcp FI_TCP_IFACE=eth0 MPIR_CVAR_CH4_CMA_ENABLE=0
ctest --test-dir build/native -V --no-tests=error --output-junit /tmp/ctest.xml
python3 -B scripts/check_ctest.py /tmp/ctest.xml
python3 -B scripts/benchmark_toolchain.py --llvm /opt/llvm/bin --mpiexec "$(command -v mpiexec)" \
    --linking static --revision "$(sha256sum /tmp/project.tar.gz | cut -d' ' -f1)" \
    > /tmp/toolchain-timing.json
GUEST
tail -5 "$setup/build.log"
container cp "$a:/tmp/ctest.xml" "$setup/ctest.xml"
chmod 600 "$setup/ctest.xml"
container cp "$a:/tmp/toolchain-timing.json" "$setup/toolchain-timing.json"
chmod 600 "$setup/toolchain-timing.json"
container cp "$a:/tmp/mpi.tar.gz" "$setup/mpi.tar.gz"
chmod 600 "$setup/mpi.tar.gz"
container cp "$setup/mpi.tar.gz" "$b:/tmp/mpi.tar.gz"
run_setup "$b" "$setup/worker.sh" >"$setup/worker.log" 2>&1 <<'GUEST'
export DEBIAN_FRONTEND=noninteractive
apt-get update
apt-get install -y --no-install-recommends libxml2 zlib1g libstdc++6 libc++abi1-19
mkdir -p /opt/llvos/build/deps/mpi
tar -xzf /tmp/mpi.tar.gz -C /opt/llvos/build/deps/mpi
for compiler in lean leanc lake llvos llvos-as llvos-dis llvos-opt llvos-link llvos-lsp llvos-lli mpicc llvm-as llvm-dis opt lli; do
    if command -v "$compiler"; then exit 1; fi
done
GUEST
python3 -B tests/multihost.py --guests "$a" "$b" --name "$name" --output "$root/runs"
