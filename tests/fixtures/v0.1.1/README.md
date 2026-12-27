# Revision 6 floating-point replay

These six streams came from one run of the public
[mixed-precision example](../../../examples/floating.llo) at tag
`v0.1.1` (`7780c69974808a4348a4b7d29d07f09b498399f7`). The compiler
and runtime were built together with LLVM 23.1.7 and MPICH 5.0.3 on
Apple Silicon. The run used the default placement and policy.
The two binary64 sums are 40 and 34.

To reproduce with the v0.1.1 compiler and runtime, run

```sh
.lake/build/bin/llvos examples/floating.llo -o build/floating
trace=$(mktemp -d)
FI_PROVIDER=tcp LLVOS_WINDOW_TRACE="$trace" LLVOS_PROTOCOL_TRACE="$trace" \
  LLVOS_LIFETIME_TRACE="$trace" mpiexec -np 2 build/floating
.lake/build/bin/llvos --check-traces examples/floating.llo 2 "$trace" --lifetime
```

The run identifier and completion order can vary. Keep these original bytes
so replay tests exercise the previous release's encoder.
