"""Exercise private evidence checks in public CI with synthetic records."""

from copy import deepcopy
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
from multihost import INPUTS, SUITE, check_cache, check_trace, schedule, validate_schedule


class QualificationTests(unittest.TestCase):
    def test_vm_schedule(self):
        jobs = schedule()
        self.assertEqual(len(jobs), 30)
        for name in INPUTS:
            self.assertEqual({(j["mode"], tuple(j["slots"])) for j in jobs if j["name"] == name
                              and not j.get("error") and not j.get("trace")},
                             {("source", (1,)), ("image", (2,)), ("source", (1, 1)), ("image", (2, 1))})
        self.assertEqual([(j["mode"], j.get("cache")) for j in jobs if "trace" in j],
                         [("image", "miss"), ("embedded", "hit"), ("embedded", None)])
        guests = [dict(name=n, ip=n, boot=n, hostname=n) for n in ("a", "b")]
        names = {"llvos-run", "llvos-lli", "llvos-image", "reverse"} | {f"{n}.image" for n in INPUTS}
        report = dict(complete=True, suite=SUITE, guests=guests,
                      sources={job["name"]: "input" for job in jobs},
                      binaries={n: {"sha256": dict(a="one", b="one")} for n in names},
                      jobs=[dict(spec=j) for j in jobs])
        validate_schedule(report)
        for mutate in (lambda r: r["guests"][0].update(boot="b"),
                       lambda r: r["jobs"].pop(),
                       lambda r: r["jobs"][0]["spec"].update(slots=[2, 1]),
                       lambda r: r["binaries"].pop("llvos-run"),
                       lambda r: r["binaries"]["reverse"]["sha256"].update(b="other"),
                       lambda r: r["sources"].pop("wait"),
                       lambda r: r.update(complete=False)):
            changed = deepcopy(report)
            mutate(changed)
            with self.assertRaises(AssertionError):
                validate_schedule(changed)

    def test_reverse_trace(self):
        inp = dict(entry="@run", limit=1000000, placement=[2, 2, 0], ranks=3, processes=3,
                   program="a" * 64, parameters=[dict(name="data", access=2, type=64, length=4,
                       sha256="73e200e2b048c86d4e8c86b86bf62bbda84c7384e34e250b01aa30ab29d234a4")])
        record = dict(format="llvos.trace", generation=1, runtime=1, image=1, trace=1,
                      inputs=inp, arrays=[dict(name="data",
                          sha256="11f24b88c083933c2ef896f0edf4e61cfccd22ea2e8bb5e72774d93183ccf98b")],
                      events=[["block", 0], ["launch", 0, 0], ["borrow", 0, 0, 0, 4, 2],
                              ["wait", 0], ["commit", 0, 0, 4], ["return", 0]],
                      results=[], error="")
        check_trace(record)
        for damaged in (dict(trace=2), dict(arrays=[]), dict(events=record["events"][:-1]),
                        dict(inputs=dict(inp, placement=[0, 1, 2])), dict(inputs=dict(inp, parameters=[]))):
            with self.assertRaises(AssertionError):
                check_trace({**record, **damaged})

    def test_cross_host_cache(self):
        good = "\n".join(f"LLVOS {kind} rank={rank} {detail}" for rank in range(3)
                         for kind, detail in [("cache", "status=hit lookup_ms=0 load_ms=1 store_ms=0"),
                                              ("phases", "bind_ms=1"), ("timing", "read_ms=1")])
        check_cache(good, 3, "hit")
        for bad in (good.replace("rank=1", "rank=0"), good.replace("hit", "miss", 1),
                    good.replace("load_ms", "compile_ms"), good + "\nerror"):
            with self.assertRaises(AssertionError):
                check_cache(bad, 3, "hit")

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
        report = dict(guests=[{"name": g} for g in hashes], jobs=[],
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
