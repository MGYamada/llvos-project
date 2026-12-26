"""Negative controls made from private copies of a successful two-VM run."""

from pathlib import Path
import shutil
import tempfile

from native import check, run


def damaged(compiler, captures, env=None):
    mixed = captures / "multihost-2+1"
    other = captures / "multihost-1+2"
    veto = captures / "shared-1+1-budget"
    outcomes = {}

    def trial(label, reason, change, rejected=False):
        with tempfile.TemporaryDirectory(prefix="llvos-boot-") as tmp:
            root = Path(tmp)
            shutil.copytree(veto if rejected else mixed, root, dirs_exist_ok=True)
            change(root)
            args = [compiler, "--check-multihost-traces"]
            if rejected:
                args.extend([captures / "shared.llo", 2, root, "--rejected"])
            else:
                args.extend([captures / "multihost.llo", 3, root])
            _, err = run(args, success=not reason, env=env)
            if reason:
                check(reason in err, (label, err))
                outcomes[label] = err.strip()

    def profile(directory, rank):
        return directory / f"rank-{rank}.llvhost"

    def replace_rows(rank, source, start=3, stop=8):
        def change(root):
            target = profile(root, rank)
            rows = target.read_text().splitlines()
            donor = profile(mixed, source).read_text().splitlines()
            rows[start:stop] = donor[start:stop]
            target.write_text("\n".join(rows) + "\n")
        return change

    def different_map(root):
        for file in root.glob("*.llvhost"):
            file.write_text(file.read_text().replace("\n[0,0,2]\n", "\n[0,1,2]\n"))

    def other_launch(root):
        for file in other.glob("*.llvhost"):
            shutil.copyfile(file, root / file.name)

    def without_data(root):
        for ext in ("llvtrace", "llvproto"):
            for file in root.glob(f"*.{ext}"):
                file.unlink()

    trial("another launch", "belong to different runs", other_launch)
    trial("another domain map", "different domain maps", different_map)
    trial("one kernel with aliases", "host names", replace_rows(2, 0, 5, 6))
    trial("two kernels with one name", "host names", replace_rows(2, 0, 3, 5))
    trial("one kernel", "at least two distinct hosts", replace_rows(2, 0))
    trial("domain crosses hosts", "domain spans", replace_rows(1, 2))
    trial("missing host", "expected 3 rank traces", lambda d: profile(d, 2).unlink())
    trial("missing finalization", "missing finalization marker",
          lambda d: (d / "rank-2.llvlife").write_text(
              (mixed / "rank-2.llvlife").read_text().removesuffix("end\n")))
    trial("work after veto", "activity or completion",
          lambda d: (d / "rank-1.llvproto").write_text(
              (veto / "rank-1.llvproto").read_text() + "wait 1 0 5 0\n"), True)
    trial("partial family after veto", "incomplete LLVOS_WINDOW_TRACE",
          lambda d: (d / "rank-1.llvtrace").unlink(), True)
    trial("veto with life and host recorders only", None, without_data, True)
    print(f"Rejected {len(outcomes)} inconsistent multi-host captures", flush=True)
    return outcomes
