"""Generation 1 boundary tests for the Lean checker, compiled entry and MPI."""

from pathlib import Path
import sys
import tempfile

from launch import Campaign
from native import check, rows, run


SEED = """llo 1
system @cells = ring 3
define llo @boot(i64 %seed) {
  %t = spawn @identity(i64 %seed) on all
  wait %t
  ret void
}
"""

UPDATE = """llo 1
system @cells = ring 5
define double @affine(double %x, double %a, double %b) {
  %prod = fmul double %x, %a
  %sum = fadd double %prod, %b
  ret double %sum
}
define kernel @apply(inout double %dst, double %a, double %b) {
  %old = load double %dst, %index
  %new = call double @affine(double %old, double %a, double %b)
  store double %new to %dst
  ret void
}
define llo @boot(double %a, double %b) {
  %x = alloc double 8 across all
  %t = launch @apply(%x, %a, %b)
  wait %t
  %w = borrow.window read %x on 1
  %field, %v = reduce.maximum double %w on all
  close %w
  release %field
  %u = launch @apply(%x, %a, %v)
  wait %u
  %r = borrow.window read %x on 1
  %answer = reduce.maximum double %r
  close %r
  print double %answer
  release %answer
  release %x
  ret void
}
"""

HALO = """llo 1
system @cells = ring 5
define kernel @init(write i64 %dst) {
  %i = add i64 %dst.base, %index
  store i64 %i to %dst
  ret void
}
define kernel @neighbors(read i64 %src, write i64 %dst) {
  %x = load.offset i64 %src, -1
  %y = load.offset i64 %src, 1
  %z = add i64 %x, %y
  %r = add i64 %z, %index
  store i64 %r to %dst
  ret void
}
define llo @boot() {
  %x = alloc i64 16 across all
  %y = alloc i64 16 across all
  %left, %right = split %x at 8
  %lo, %hi = split %y at 8
  %s = launch @init(%right)
  wait %s
  %t = launch @neighbors(%right, %hi)
  wait %t
  %w = borrow.window read %hi on 1
  %v = reduce.add i64 %w
  close %w
  print i64 %v
  %src = merge %left, %right
  %dst = merge %lo, %hi
  release %src
  release %dst
  ret void
}
"""


def declarations(c):
    path = c.root / "syntax.llo"
    path.write_text("; first comment\n\n" + SEED)
    run([c.compiler, "--check", path, "--llvos-arg=seed=0"], env=c.env)
    for text, hint in [
            (SEED.removeprefix("llo 1\n"), "first non-comment"),
            ("llo 1\n" + SEED, "duplicate"),
            (SEED.replace("llo 1", "llo 2"), "generation"),
            (SEED.replace("llo 1", "llo 1 1"), "generation"),
            (UPDATE.replace("double", "f64"), "float or double"),
            (UPDATE.replace("%field, %v =", "%field ="), "on all"),
            (UPDATE.replace("reduce.maximum", "window.max"), "unsupported"),
            (UPDATE.replace("load double %dst, %index", "load.offset double %dst, 1"), "read slice"),
            (UPDATE.replace("@apply(%x, %a, %b)", "@apply(double %a) write %x"), "launch"),
            (UPDATE.replace("double %old, double %a", "i64 %old, double %a"), "signature")]:
        path.write_text(text)
        _, err = run([c.compiler, "--check", path], env=c.env, success=False)
        check(hint in err, err)
    path.write_text(SEED.replace("  %t =", "  %x = alloc i64 %seed across all\n  release %x\n  %t ="))
    _, err = run([c.compiler, "--check", path, "--llvos-arg=seed=0"], env=c.env, success=False)
    check("seed" in err, err)


def header(c, build):
    # An older same-ABI implementation can decline an unfamiliar requirement.
    src = c.root / "probe.c"
    src.write_text("""#include "LLVOSABI.h"
#include <assert.h>
#include <string.h>
int main(void) {
  assert(LLVOS_GENERATION == 1 && LLVOS_RUNTIME == 1 && LLVOS_IMAGE == 1 && LLVOS_TRACE == 1);
  assert(LLVOS_RANK_ABI == 65537 && !strcmp(LLVOS_ENTRY_NAME, "llvos_entry_v1_1"));
  assert(!strcmp(LLVOS_IMAGE_PREFIX, "LLVOS|IMAGE|1|1|"));
  assert(!strcmp(LLVOS_TRACE_HEADER, "G1 T1 R1 I1"));
  uint64_t req[] = { (LLVOS_OP_SPAWN << 16) | LLVOS_TYPE_I64,
                     (LLVOS_OP_MAXIMUM << 16) | LLVOS_TYPE_F64 };
  assert(llvos_supports(LLVOS_RANK_ABI, req, 2));
  assert(!llvos_supports(LLVOS_RANK_ABI, 0, 1));
  assert(!llvos_supports(1, req, 2));
  assert(!llvos_supports(65538, req, 2));
  req[1] = 65535;
  assert(!llvos_supports(LLVOS_RANK_ABI, req, 2));
  req[1] = ((uint64_t) 65535 << 16) | LLVOS_TYPE_I64;
  assert(!llvos_supports(LLVOS_RANK_ABI, req, 2));
  req[1] = (LLVOS_OP_FIELDMUL << 16) | LLVOS_TYPE_I64;
  assert(!llvos_supports(LLVOS_RANK_ABI, req, 2));
}
""")
    probe = c.root / "probe"
    run(["cc", "-I", build / "generated", src, "-o", probe])
    run([probe])


def parameter_run(c, build, name, text, flags, values):
    path, exe = c.build(name, text)
    bc = path.with_suffix(".bc")
    run([build / "bin/llvos-as", path, "-o", bc], env=c.env)
    for i, cmd in enumerate([[exe], [build / "bin/llvos-lli", "--llvos-broadcast", bc]]):
        trace = c.root / f"{name}-traces-{i}"
        trace.mkdir()
        env = dict(c.env, **{"LLVOS_" + kind + "_TRACE": str(trace)
                              for kind in ("LIFETIME", "PROTOCOL", "WINDOW")})
        ref, _ = run([c.compiler, "--run-ref", path, 3, *flags], env=c.env)
        out, _ = run([c.launcher, "-n", 3, *cmd, *flags], env=env)
        check(rows(out) == rows(ref), (out, ref))
        check([v for row in rows(out).values() for _, v in row] == values, out)
        for source in [bc, path]:
            run([c.compiler, "--check-traces", source, 3, trace, "--lifetime", *reversed(flags)], env=c.env)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="llvos-abi-") as root:
        launcher, config = map(Path, sys.argv[1:])
        c = Campaign(Path(root), launcher, config)
        header(c, config.parent)
        declarations(c)
        parameter_run(c, config.parent, "seed", SEED, ["--llvos-arg=seed=0"], [0] * 3)
        parameter_run(c, config.parent, "update", UPDATE,
                      ["--llvos-arg=a=2.0", "--llvos-arg=b=1.5"], ["f0x4012000000000000"])
        image = c.build("offset", HALO)
        for n, placement in [(1, "0,0,0,0,0"), (4, "3,0,2,3,0")]:
            out, _, _ = c.launch(image, n, LLVOS_PLACEMENT=placement)
            # Each interior value appears twice, the two endpoints once.
            check([v for row in rows(out).values() for _, v in row] ==
                  [2 * sum(range(8, 16)) - 8 - 15 + sum(range(8))], out)
    print("Verified LLO generation, ABI requirements, argument snapshots and relative halo reads")
