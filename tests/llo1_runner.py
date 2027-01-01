"""Shared subprocess assertions for the LLVM-backed LLO 1 integration tests."""
from pathlib import Path
from llo1 import invoke


class Runner:
    def __init__(self, argv, work):
        self.tools, self.llvm, self.mpi = map(Path, argv[1:4])
        self.work = Path(work)
        self.cli = self.tools / "llvos"
        self.runner = self.tools / "llvos-image"
        self.file = self.work / "program.llo"
        self.image = self.file.with_suffix(".image")

    def reject(self, source, error):
        self.file.write_text(source)
        invoke(self.cli, "--check", self.file, error=error)

    def compile(self, source, name="program", options=()):
        self.file = self.work / f"{name}.llo"
        self.image = self.file.with_suffix(".image")
        self.file.write_text(source)
        invoke(self.cli, "--emit-image", self.file, "-o", self.image, *options)
        invoke(self.cli, "--check-image", self.image)
        self.options = options
        return self.image

    def compare(self, expected, args=(), *, error=None, n=3, placement=None, flags=(), levels=("-O0", "-O2")):
        options = ["--dump-arrays", *flags, *("--llvos-arg=" + a for a in args)]
        ref = invoke(self.cli, "--run-ref", self.file, n, *self.options, *options, error=error)
        if ref != expected:
            raise AssertionError(("Lean", self.file.read_text(), args, ref, expected))
        ir = invoke(self.cli, "--emit-llvm", self.file, n, 0, *self.options, *options[1+len(flags):])
        invoke(self.llvm / "opt", "-passes=verify", "-disable-output", "-", stdin=ir)
        for opt in levels:
            actual = invoke(self.mpi, "-n", n, self.runner, self.image, opt, *options,
                            placement=placement, error=error)
            if actual != ref:
                raise AssertionError((opt, self.file.read_text(), args, placement, actual, ref))

    def distributed(self, args, parts, *, placement=None, error=None, options=()):
        cmd = [self.mpi]
        for buffers in parts:
            if len(cmd) > 1:
                cmd.append(":")
            cmd.extend(["-n", 1, self.runner, self.image, "--dump-arrays", *options])
            cmd.extend("--llvos-arg=" + a for a in args)
            cmd.extend("--llvos-part=" + b for b in buffers)
        return invoke(*cmd, placement=placement, error=error)
