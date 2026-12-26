"""Negative controls for the CI proof gate. No Mathlib installation needed."""

import json
import unittest

from check_axioms import check_reports, declarations


def message(line, data):
    return json.dumps({"fileName": "Audit.lean", "severity": "information",
                       "pos": {"line": line}, "data": data})


class AuditTest(unittest.TestCase):
    def setUp(self):
        self.expected = declarations("import Foo\n#print axioms Foo.a\n#print axioms Foo.b")
        self.a = message(2, "'Foo.a' depends on axioms: [propext,\n Classical.choice, Quot.sound]")
        self.b = message(3, "'Foo.b' does not depend on any axioms")

    def test_complete_in_any_order(self):
        self.assertEqual(check_reports(self.expected, [self.b, self.a]),
                         {"propext", "Classical.choice", "Quot.sound"})

    def test_bad_inventory(self):
        for text in ["", "#print axioms", "#print axioms A\n#print axioms A"]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                declarations(text)

    def test_bad_coverage(self):
        for rows in [[self.a], [self.b, self.b], [self.a, self.b, self.a],
                     [message(2, "'Foo.b' does not depend on any axioms"), self.b],
                     [message(2, "'Foo.a' depends on axioms: [propext"), self.b]]:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                check_reports(self.expected, rows)

    def test_extra_axiom(self):
        for axiom in ["sorryAx", "Lean.trustCompiler", "Foo.unproved"]:
            row = message(2, f"'Foo.a' depends on axioms: [propext, {axiom}]")
            with self.subTest(axiom=axiom), self.assertRaisesRegex(ValueError, "unexpected axioms"):
                check_reports(self.expected, [row, self.b])


if __name__ == "__main__":
    unittest.main()
