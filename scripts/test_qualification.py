"""Exercise private evidence checks in public CI with synthetic records."""

from collections import Counter
from io import BytesIO
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from xml.etree import ElementTree as ET

from check_ctest import check_ctest, REQUIRED
from verify_vm import compare_archive, summarize

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tests"))
from multihost import Campaign, SUITE, check_cache, check_short_windows, source, split_worker


class QualificationTests(unittest.TestCase):
    def test_short_window_policy(self):
        for name in ("memory", "split", "split-reverse"):
            writes = int(name != "memory")
            common = dict(partials=1 + writes, updates=4 * (1 + writes))
            rma = Counter(get=3, put=writes, **common)
            messages = Counter(messages=3 + writes, **common)
            check_short_windows(name, messages)
            with self.assertRaises(AssertionError):
                check_short_windows(name, rma)

    def test_linked_worker(self):
        lib, entry = split_worker(source("llvm-worker"))
        self.assertIn("define i64 @triangular", lib)
        self.assertNotIn("llo 1", lib)
        self.assertNotIn("define kernel", lib)
        self.assertTrue(entry.startswith("llo 1\ndefine kernel"))
        self.assertIn("define llo @boot", entry)

    def test_vm_schedule(self):
        original = Campaign.schedule(1)
        previous = Campaign.schedule(2)
        floating = Campaign.schedule(3)
        control = Campaign.schedule(4)
        inputs = Campaign.schedule(5)
        extents = Campaign.schedule(6)
        linked_jobs = Campaign.schedule(7)
        current = Campaign.schedule(SUITE)
        self.assertEqual(tuple(map(len, (original, previous, floating, control, inputs, extents, linked_jobs, current))),
                         (62, 73, 77, 82, 87, 91, 101, 104))
        self.assertEqual(previous[:62], original)
        self.assertEqual(floating[:73], previous)
        self.assertEqual(control[:77], floating)
        self.assertEqual(inputs[:82], control)
        self.assertEqual(extents[:87], inputs)
        self.assertEqual(linked_jobs[:91], extents)
        self.assertEqual(current[:101], linked_jobs)
        self.assertEqual(current[101:], [(name, name, (2, 1), None, {})
                                         for name in ("gradient-descent", "matmul", "tensor-contract")])
        self.assertEqual([(key, opts["delivery"], opts.get("veto")) for key, *_, opts in inputs[82:]],
                         [("lli", "source", None), ("lli", "bitcode", None),
                          ("lli", "missing", "input"), ("lli", "corrupt", "input"),
                          ("from-bc", "deployed", None)])
        self.assertEqual(extents[87:], [
            (key, "profile", (2, 1), None, dict(delivery=mode, length=n))
            for key, mode in (("profile-lli", "bitcode"), ("profile-deployed", "deployed"))
            for n in (256, 512)])
        for offset, suffix in [(91, "lli"), (95, "deployed")]:
            linked, *runs = current[offset:offset+4]
            self.assertEqual(linked[:3], ("linked-" + suffix, "llvm-worker", (2, 1)))
            self.assertEqual([(k, opts["cache"], opts["binding"]) for k, *_, opts in runs], [
                ("parameters-" + suffix, status, values) for status, values in
                [("miss", [5, 3, 7, 1]), ("hit", [5, 3, 7, 1]), ("miss", [1, 8, 23, 0])]])
        self.assertEqual(linked_jobs[99:], [
            ("device-split-lli", "device-split", (1, 1), None, dict(delivery="bitcode", length=n))
            for n in (513, 515)])
        self.assertEqual([(name, slots, probe, opts.get("policy"))
                          for _, name, slots, probe, opts in floating[73:]], [
            ("floating", (1, 1), None, None), ("fp-pairs", (1, 1), "fp", None),
            ("floating", (2, 1), None, None), ("fp-pairs", (2, 1), "fp", "parity"),
        ])
        self.assertEqual([(name, slots, probe, opts.get("policy"))
                          for _, name, slots, probe, opts in control[77:]], [
            ("decision", (2, 2), None, "decision"), ("subgroup", (2, 2), None, None),
            ("feedback", (1, 1), None, None), ("jacobi-f64", (1, 1), None, None),
            ("llvm-worker", (2, 1), None, None),
        ])

    def test_cross_host_cache(self):
        good = "\n".join(f"LLVOS {kind} rank={rank} {detail}" for rank in range(3)
                         for kind, detail in [("cache", "status=hit lookup_ms=0 load_ms=1 store_ms=0"),
                                              ("phases", "bind_ms=1"), ("timing", "read_ms=1")])
        check_cache(good, 3, "hit")
        for bad in (good.replace("rank=1", "rank=0"), good.replace("hit", "miss", 1),
                    good.replace("load_ms", "compile_ms"), good + "\nerror"):
            with self.assertRaises(AssertionError):
                check_cache(bad, 3, "hit")

    def test_cross_host_decisions(self):
        for name, crossings, syncs in (("decision", 6, 12), ("subgroup", 1, 2)):
            counts = Counter({"flow-receive": crossings, "flow-confirm": crossings,
                              "flow-sync": syncs})
            Campaign.coverage(name, (2, 2), counts)
            for event in counts:
                for delta in (-1, 1):
                    altered = counts.copy()
                    altered[event] += delta
                    with self.assertRaises(AssertionError):
                        Campaign.coverage(name, (2, 2), altered)

    def test_suites(self):
        suite = ET.Element("testsuite")
        for name in sorted(REQUIRED):
            ET.SubElement(suite, "testcase", status="run", name=name)
        self.assertEqual(check_ctest(BytesIO(ET.tostring(suite))), len(REQUIRED))
        for tag in ("failure", "error", "skipped"):
            flag = ET.SubElement(suite[0], tag)
            with self.assertRaises(SystemExit):
                check_ctest(BytesIO(ET.tostring(suite)))
            suite[0].remove(flag)
        suite.append(suite[0])
        with self.assertRaises(SystemExit):
            check_ctest(BytesIO(ET.tostring(suite)))
        del suite[-2:]
        with self.assertRaises(SystemExit):
            check_ctest(BytesIO(ET.tostring(suite)))

    def test_capture(self):
        with tempfile.TemporaryDirectory() as folder:
            source, bundle = Path(folder) / "stream", Path(folder) / "bundle.tar.gz"
            source.write_bytes(b"original")
            expected = {"stream": source}
            for names, mode in [(["stream"], 0o644), (["extra"], 0o600), ([], 0o600),
                                (["stream", "stream"], 0o600), (["stream"], 0o600)]:
                source.chmod(mode)
                with tarfile.open(bundle, "w:gz") as archive:
                    for name in names:
                        archive.add(source, arcname=name)
                if names == ["stream"] and mode == 0o600:
                    self.assertEqual(compare_archive(bundle, expected, private=True), 1)
                    source.write_bytes(b"modified")
                with self.assertRaises(SystemExit):
                    compare_archive(bundle, expected, private=True)

    def test_identical_binary(self):
        hashes = {"a": "one", "b": "two"}
        report = dict(guests=[{"name": g} for g in hashes], jobs=[], negative_controls={},
                      binaries={"example": {"sha256": hashes}})
        with self.assertRaises(SystemExit):
            summarize(report)
        hashes["b"] = "one"
        self.assertEqual(summarize(report)["binaries"], {"example": "one"})
        del hashes["b"]
        with self.assertRaises(SystemExit):
            summarize(report)


if __name__ == "__main__":
    unittest.main()
