#!/usr/bin/env bash
# Project-local, CPU-only reference implementation of MPI 5.0.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/deps
cd build/deps

version=5.0.3
prefix="$PWD/mpi"
archive="mpich-$version.tar.gz"
expected=918238f0f68360f4b101138fe83f458a2b10851403de45f330b384acdfc6630d
if [[ ! -f "$archive" ]]; then
    curl --fail --location --retry 3 "https://www.mpich.org/static/downloads/$version/$archive" \
        --output "$archive.part"
    mv "$archive.part" "$archive"
fi
if command -v sha256sum >/dev/null; then
    printf '%s  %s\n' "$expected" "$archive" | sha256sum -c -
else
    printf '%s  %s\n' "$expected" "$archive" | shasum -a 256 -c -
fi
if [[ -x "$prefix/bin/mpichversion" ]] && "$prefix/bin/mpichversion" | grep -F "Version:" | grep -Fq "$version"; then
    printf 'MPICH %s already installed at %s\n' "$version" "$prefix"
    exit 0
fi
if [[ ! -x "mpich-$version/configure" ]]; then
    tar -xzf "$archive"
fi
cd "mpich-$version"
./configure --prefix="$prefix" --disable-static --disable-fortran --disable-cxx \
    --without-cuda --without-hip --without-ze --with-device=ch4:ofi \
    --with-libfabric=embedded --with-hwloc=embedded --with-datatype-engine=dataloop \
    CFLAGS="${CFLAGS:--O1}"
make -j "${JOBS:-4}"
make install
