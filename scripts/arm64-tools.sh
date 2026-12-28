#!/usr/bin/env bash
# Shared by single-host CI and the Apple VM builder. Fetch on either OS.
set -euo pipefail
action=$1
cache=$2
case $3 in
    native|proofs) job=$3 ;;
    *) echo "Expected native or proofs" >&2; exit 2 ;;
esac

archive() {
    local file="$cache/$1" url="$2" hash="$3"
    if [[ "$action" == fetch && ! -f "$file" ]]; then
        curl --fail --silent --show-error --location --retry 3 --output "$file.part" "$url"
        verify "$hash" "$file.part"
        mv "$file.part" "$file"
    else
        verify "$hash" "$file"
    fi
}

verify() {
    if command -v sha256sum >/dev/null; then
        printf '%s  %s\n' "$1" "$2" | sha256sum -c -
    else
        printf '%s  %s\n' "$1" "$2" | shasum -a 256 -c -
    fi
}

case "$action" in
    fetch) mkdir -p "$cache" ;;
    install) [[ "$(uname -sm)" == "Linux aarch64" ]] ;;
    *) echo "Expected fetch or install" >&2; exit 2 ;;
esac

archive lean-arm64.tar.zst \
    https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux_aarch64.tar.zst \
    35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726
if [[ "$job" == native ]]; then
    archive llvm-arm64.tar.zst \
        https://github.com/llvm/llvm-project/releases/download/llvmorg-23.1.7/LLVM-23.1.7-Linux-ARM64.tar.zst \
        c857d14fc85529a275f37299592886b6e15054200c33694527a07f34fc216260
fi
if [[ "$action" == install ]]; then
    mkdir /opt/lean
    tar --zstd -xf "$cache/lean-arm64.tar.zst" --strip-components=1 -C /opt/lean
    if [[ "$job" == native ]]; then
        mkdir /opt/llvm
        zstd -dc --long=30 "$cache/llvm-arm64.tar.zst" | tar -xf - -C /opt/llvm \
            --strip-components=1 --wildcards '*/include/llvm*' '*/lib/libLLVM*.a' \
            '*/bin/llvm-config' '*/bin/llvm-as' '*/bin/llvm-dis' '*/bin/llc' \
            '*/bin/llvm-extract' '*/bin/llvm-link' '*/bin/opt' '*/bin/lli'
        for tool in llvm-as llvm-dis opt lli; do
            /opt/llvm/bin/"$tool" --version
        done
    fi
fi
