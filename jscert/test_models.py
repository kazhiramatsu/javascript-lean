"""Mutation controls use in-memory copies of the replay ledgers."""
import csv
from io import StringIO
from pathlib import Path
import unittest

import models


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
