#!/usr/bin/env bash
# Run with bash concept/test.sh. Only use the trusted worker and plan in this demo.
set -euo pipefail
cd "$(dirname "$0")"
out=../.lake/concept
mkdir -p "$out"
config=${LLVM_CONFIG:-$(command -v llvm-config || echo /opt/homebrew/opt/llvm/bin/llvm-config)}
bin=$("$config" --bindir)

if lean --features | grep -q LLVM; then
    echo 'Worker: Lean -> LLVM'
    lean -b "$out/Worker.bc" Worker.lean
else
    echo 'Worker: Lean -> C -> LLVM'
    lean -c "$out/Worker.c" Worker.lean
    leanc -O2 -emit-llvm -c "$out/Worker.c" -o "$out/Worker.bc"
fi
# Discard Lean initialization and boxing code. Only square runs in the JIT.
"$bin/llvm-extract" --func=square -S "$out/Worker.bc" -o "$out/square.ll"
sed -n '/^target /p' "$out/square.ll" > "$out/target.ll"
link_mode=
if [[ ${LLVOS_STATIC_LLVM:-OFF} == ON ]]; then link_mode=--link-static; fi
flags=$("$config" $link_mode --ldflags --libs orcjit native irreader --system-libs)
read -r -a libs <<< "${flags//$'\n'/ }"
mpicxx -std=c++17 -Wall -Wextra -I"$("$config" --includedir)" RankJIT.cpp \
    -o "$out/rank-jit" "${libs[@]}"

for n in 1 2 3; do
    dir="$out/n$n"
    lean --run Emit.lean squares.llo "$n" "$dir/plan"
    echo "rank=0 site=1 result=$((n*n))" > "$dir/expected"
    for ((i=0; i<n; i++)); do
        file="rank-$i.ll"
        cat "$out/target.ll" "$dir/plan/$file" | \
            "$bin/llvm-link" -S "$out/square.ll" - -o "$dir/$file"
        echo "rank=$i site=0 result=$((i*i))" >> "$dir/expected"
    done
    mpiexec -n "$n" "$out/rank-jit" "$dir" > "$dir/actual"
    diff -u <(sort "$dir/expected") <(sort "$dir/actual")
    echo "n=$n OK"
    sort "$dir/actual"
done
