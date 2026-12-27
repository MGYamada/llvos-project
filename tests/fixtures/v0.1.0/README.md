# Revision 4 replay fixture

These six files came from one run of `examples/mixed.llo` built from tag
`v0.1.0` (`aa1f6b098ec0ed06a015e1f61a0fec24f283dd20`) with LLVM 23.1.7
and MPICH 5.0.3 on Apple Silicon. The example prints 10 and 60.
Only the public example's Window, protocol and lifetime streams are included.
Keep the original bytes so the test can detect changes to the wire format.

To reproduce the capture with the **old** compiler and runtime, run

```sh
.lake/build/bin/llvos examples/mixed.llo -o build/mixed
trace=$(mktemp -d)
FI_PROVIDER=tcp LLVOS_WINDOW_TRACE="$trace" LLVOS_PROTOCOL_TRACE="$trace" \
  LLVOS_LIFETIME_TRACE="$trace" mpiexec -np 2 build/mixed
```

The run identifier and timing-dependent completions can vary.
