# Checked LLVM intrinsics in LLO 1

Call an intrinsic by its LLVM name. The `.llo` source needs no declaration.
Entries, kernels and scalar helpers use the same signatures.

```llvm
llo 1
define llo @trig(double %x) system %size {
  %s = call double @llvm.sin.f64(double %x)
  %c = call double @llvm.cos.f64(double %x)
  ret double %s, double %c
}
```

Save this as `trig.llo` and run `llvos --run-ref trig.llo 2 --llvos-arg=x=0`.
It returns `f0x0000000000000000 f0x3ff0000000000000`, the bits of 0 and 1.
The same program runs with `mpiexec -n 2 llvos-lli trig.llo --llvos-arg=x=0`.

The [wave kernel](../examples/llo1-waves.llo) uses both functions to sum
two point sources. To evaluate three points, start the four outputs at zero.

```sh
mpiexec -n 3 llvos-lli examples/llo1-waves.llo --dump-arrays \
  --llvos-arg=width=3 --llvos-arg=offset=1 --llvos-arg=wavelength=8 \
  '--llvos-arg=plusC=[0,0,0]' '--llvos-arg=plusS=[0,0,0]' \
  '--llvos-arg=minusC=[0,0,0]' '--llvos-arg=minusS=[0,0,0]'
```

## Scope and checking

The [Lean catalog](../LLVOS/LLO1/Intrinsic.lean) defines 93 LLVM 23.1.7
base names. The LLVM library importer uses a list generated from this
catalog. Imported `.ll` and `.bc` helpers still need LLVM declarations.
Lean checks the full overload, result, arguments, immediate constants
and SSA dominance when admitting source and again when loading an Image.
Intrinsic calls do not consume extra basic block visits.

A supported operation computes a scalar or pair from scalar inputs and
fixed literal options. LLO has no vectors, pointer operands, target
registers or mutable floating-point environment. The catalog excludes
memory operations, target-specific intrinsics, clocks, optimizer queries
such as `llvm.is.constant`, constrained floating-point operations and
arbitrary external calls. Fast-math flags are outside this subset.

In the following tables `F` stands for `float` or `double` with name suffix
`f32` or `f64`. `I` and `J` stand for independent integer types from `i1`
through `i64`. Prefix each name with `@llvm.` and append the suffixes in
the indicated order. For example, `llvm.fptosi.sat.i16.f64` takes a
`double` and returns an `i16`.

## Floating point

| Base names | Suffix | Arguments | Result |
| --- | --- | --- | --- |
| `sqrt`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `sinh`, `cosh`, `tanh` | F | F | F |
| `exp`, `exp2`, `exp10`, `log`, `log2`, `log10` | F | F | F |
| `fabs`, `canonicalize`, `arithmetic.fence` | F | F | F |
| `floor`, `ceil`, `trunc`, `round`, `roundeven`, `rint`, `nearbyint` | F | F | F |
| `atan2`, `pow`, `copysign` | F | F, F | F |
| `minimum`, `maximum`, `minnum`, `maxnum`, `minimumnum`, `maximumnum` | F | F, F | F |
| `fma`, `fmuladd` | F | F, F, F | F |
| `powi`, `ldexp` | F.I | F, I | F |
| `sincos`, `sincospi`, `modf` | F | F | { F, F } |
| `frexp` | F.I | F | { F, I } |
| `is.fpclass` | F | F, literal i32 | i1 |
| `lround`, `llround`, `lrint`, `llrint`, `fptosi.sat`, `fptoui.sat` | I.F | F | I |

- Trigonometric angles are in radians. `sincospi(x)` reduces the argument
  before multiplication by π. `atan2` takes the y coordinate first.
- `fabs` and `copysign` change only the sign bit. `arithmetic.fence` and
  `ssa.copy` preserve every bit. `is.fpclass` checks a literal mask from
  0 through 1023 using the [LLVM class bits](https://llvm.org/docs/LangRef.html#llvm-is-fpclass-intrinsic).
  Masks 1 and 2 distinguish signaling and quiet NaNs.
- Arithmetic results and conversions to `float` or `double` canonicalize
  NaNs. `minimum` and `maximum` propagate NaNs. The number variants
  choose the numeric argument if exactly one is a NaN. For opposite
  zeros the smaller value is −0 and the larger is +0.
- `round`, `lround` and `llround` break ties away from zero. `roundeven`,
  `rint`, `nearbyint`, `lrint` and `llrint` break ties toward even.
  Integer rounding clamps out-of-range results and maps NaN to zero.
  The saturating conversions truncate toward zero before clamping.
- Both multiply-add variants use one fused operation. `exp10(x)` uses
  `pow(10,x)`. `powi` uses exponentiation by squaring on the magnitude
  of its signed exponent, followed by a reciprocal for negative powers.
  Use an exponent result wide enough for `frexp`, normally `i32`.
  Narrow results keep low bits. Nonfinite inputs give exponent zero.

## Integer operations and hints

| Base names | Suffix | Arguments | Result |
| --- | --- | --- | --- |
| `bswap`, `bitreverse`, `ctpop` | I | I | I |
| `ctlz`, `cttz`, `abs` | I | I, literal i1 | I |
| `fshl`, `fshr` | I | I, I, I | I |
| `clmul`, `pext`, `pdep`, `smin`, `smax`, `umin`, `umax` | I | I, I | I |
| `scmp`, `ucmp` | J.I | I, I | J |
| `sadd.sat`, `uadd.sat`, `ssub.sat`, `usub.sat`, `sshl.sat`, `ushl.sat` | I | I, I | I |
| `smul.fix`, `umul.fix`, `sdiv.fix`, `udiv.fix` | I | I, I, literal i32 | I |
| `smul.fix.sat`, `umul.fix.sat`, `sdiv.fix.sat`, `udiv.fix.sat` | I | I, I, literal i32 | I |
| `sadd.with.overflow`, `uadd.with.overflow`, `ssub.with.overflow`, `usub.with.overflow`, `smul.with.overflow`, `umul.with.overflow` | I | I, I | { I, i1 } |
| `expect` | I | I, I | I |
| `expect.with.probability` | I | I, I, literal double | I |
| `ssa.copy` | I or F | I or F | Same as input |

- `bswap` requires a multiple of 16 bits. Three-way comparisons require
  at least two result bits and return −1, 0 or 1.
- Pass `i1 false` to count a full width of zeros or keep the signed
  minimum in `abs`. With `i1 true` those inputs are invalid.
  Funnel shifts take the count modulo the width. Saturating shifts
  require a count strictly below the width.
- Fixed-point multiplication divides the full product by 2 raised to
  the scale. Division scales the numerator first. LLO rounds toward
  zero. For width W, signed scales run from 0 through W−1 and unsigned
  scales from 0 through W. Division by zero always fails. An overflowing
  fixed-point result fails unless the operation saturates.
- The expectation hints return their first argument. The optional
  probability must lie in the closed interval [0, 1].

## Pair results

Use `extractvalue` with the exact result type and a literal index of 0 or 1.
The two projected values are ordinary SSA scalars. The pair itself can
only be used by `extractvalue`.

```llvm
%p = call { i8, i1 } @llvm.uadd.with.overflow.i8(i8 %x, i8 1)
%sum = extractvalue { i8, i1 } %p, 0
%overflow = extractvalue { i8, i1 } %p, 1
```

Overflow operations return the wrapped value followed by the overflow
bit. `sincos` and `sincospi` return sine then cosine. `modf` returns the
fractional part then the integral part. `frexp` returns the significand
then the exponent.

## Explicit rounding and small floating-point formats

```llvm
%f = call float @llvm.fptrunc.round.f32.f64(double %x, metadata !"round.upward")
%bits = call i8 @llvm.convert.to.arbitrary.fp.i8.f32(float %f, metadata !"Float8E5M2", metadata !"round.tonearest", i1 true)
%y = call float @llvm.convert.from.arbitrary.fp.f32.i8(i8 %bits, metadata !"Float8E5M2")
```

Use the literal modes `round.tonearest` (ties to even),
`round.tonearestaway`, `round.towardzero`, `round.upward` or
`round.downward`. Dynamic rounding and metadata references are rejected.
`fptrunc.round` converts `double` to `float`. Use `convert.to.arbitrary.fp`
to encode either native floating type as an integer and
`convert.from.arbitrary.fp` to decode it.

| Encoding | Accepted format names in LLVM 23.1.7 |
| --- | --- |
| `i4` | `Float4E2M1FN` |
| `i6` | `Float6E3M2FN`, `Float6E2M3FN` |
| `i8` | `Float8E5M2`, `Float8E5M2FNUZ`, `Float8E4M3`, `Float8E4M3FN`, `Float8E4M3FNUZ`, `Float8E4M3B11FNUZ`, `Float8E3M4`, `Float8E8M0FNU` |

The last `i1` in `convert.to.arbitrary.fp` must be a literal. True clamps
overflow to the nearest finite limit. False produces infinity if available
and fails otherwise. A NaN requires a format with a NaN encoding. Negative
nonzero numbers in the unsigned scale format require saturation. Array
element types are unchanged. Use `zext` and `trunc` to carry an `i4` or
`i6` encoding in an `i8` array.

## Execution and failures

Known invalid operands fail during checking. The CPU lowering guards
dynamic violations before they can become LLVM poison or undefined
behavior. A violation in the entry fails when reached. A failed kernel
reports its first failing output index at the corresponding `wait`.
No output from that launch is committed. Previously published outputs
remain visible.

`--emit-llo-ir` preserves the checked LLVM calls. `--emit-llvm` produces
specialized CPU IR. For operations with target restrictions the latter
can use equivalent scalar instructions or internal helpers. For example,
the CPU backend keeps sine and cosine separate to match Lean on systems
where the combined math function rounds differently. It also uses
`llvm.arithmetic.fence` on arguments to transcendental functions so
LLVM's constant folder cannot substitute a differently rounded value
when specializing an entry argument. Transcendental
functions can depend on the host math library. Use matching environments
for bitwise replay across machines. Trace comparison remains exact.

See the [LLVM Language Reference](https://llvm.org/docs/LangRef.html#intrinsic-functions)
for intrinsic definitions and the [integration tests](../tests/llo1_intrinsics.py)
for checked examples, boundary values and MPI replay.
