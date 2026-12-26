"""Exercise private evidence checks in public CI with synthetic records."""

from io import BytesIO
from pathlib import Path
import tarfile
import tempfile
import unittest
from xml.etree import ElementTree as ET

from check_ctest import check_ctest, REQUIRED
from verify_vm import compare_archive, summarize


class QualificationTests(unittest.TestCase):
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
