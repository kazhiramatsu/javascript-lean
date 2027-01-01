"""Mutation controls use in-memory copies of the replay ledgers."""
import csv
from io import StringIO
from pathlib import Path
import unittest

import build
import models
import flow_audit


class Dependencies(unittest.TestCase):
    def test_imports(self):
        text = """module
/- prelude comment
import Phantom
/- nested -/
-/
public import First -- import Comment
import /- space -/ Second
/-!
import that points to an uninitialized lexical binding still throws.
-/
import Third
def message := "import body"
"""
        self.assertEqual(list(build.imports(text)), ["First", "Second", "Third"])

    def test_unrecognized_header(self):
        for text in ["import A trailing", "import", "import A\n/- open"]:
            with self.assertRaises(ValueError):
                list(build.imports(text))


class ProfileBoundary(unittest.TestCase):
    def test_reviewed_arithmetic_is_private(self):
        old = {"Test262CompoundNumbers": flow_audit.OLD, "Private": "v1"}
        now = {"Test262CompoundNumbers": flow_audit.WRAPPER, "Private": "v1",
               "NumberArithmetic": "current"}
        active = {"NumberArithmetic": "current"}
        flow_audit.check_profile(now, active, old)
        with self.assertRaisesRegex(ValueError, "private dependency"):
            flow_audit.check_profile({**now, "Private": "changed"}, active, old)
        for full, deps, pinned in [
            (now, now, old),
            (now, {}, old),
            (now, active, {**old, "Test262CompoundNumbers": "changed"}),
            ({**now, "Test262CompoundNumbers": "changed"}, active, old),
        ]:
            with self.assertRaisesRegex(ValueError, "arithmetic boundary"):
                flow_audit.check_profile(full, deps, pinned)


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.names = set(models.public())
        cls.rows = list(csv.DictReader(StringIO(Path("models.csv").read_text())))
        cls.groups = Path("model-judgments.csv").read_text()

    def denied(self, rows, error):
        with self.assertRaisesRegex(ValueError, error):
            models.verify_tables(models.table(rows), self.groups, self.names)

    def test_missing(self):
        self.denied(self.rows[:-1], "registration count")

    def test_foreign_theorem(self):
        first, second, *tail = self.rows
        self.denied([{**first, "theorem": second["theorem"]}, second, *tail],
                    "different judgment")

    def test_fabricated_proof(self):
        first, *tail = self.rows
        self.denied([{**first, "theorem": "Invalid.name"}, *tail], "different judgment")

    def test_unknown_declaration(self):
        with self.assertRaisesRegex(ValueError, "unknown projection theorem"):
            models.verify_tables(models.table(self.rows), self.groups, self.names - {self.rows[0]["theorem"]})

    def test_label_inflation(self):
        first, *tail = self.rows
        self.denied([{**first, "scope": "full"}, *tail], "wrong proof scope")


if __name__ == "__main__":
    unittest.main()
