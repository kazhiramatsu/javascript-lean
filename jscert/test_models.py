"""Mutation controls use in-memory copies of the replay ledgers."""
import csv
from io import StringIO
from pathlib import Path
import unittest

import build
import build_extensions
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

    def test_program_build_includes_local_imports(self):
        names = ("JFlowOrdinary", "JFlowPower", "JModelStrings")
        deps = build_extensions.graph(names, include_local=True)
        self.assertIn("JFlowArithmetic", deps["JFlowPower"])
        self.assertIn("JFlowComma", deps["JFlowArithmetic"])
        self.assertIn("JModelNumbers", deps["JFlowArithmetic"])
        self.assertIn("JOrdinary", deps["JFlowOrdinary"])
        self.assertIn("JSourceReplay", deps["JModelStrings"])
        self.assertIn("JBase", deps)
        self.assertNotIn("ObjectRules", deps)
        self.assertNotIn("FlowSpecs", deps)
        self.assertTrue(all(inputs <= deps.keys() for inputs in deps.values()))
        self.assertEqual(set(build_extensions.graph(names)), set(names))

    def test_all_program_headers_before_the_dependency_build(self):
        # Run in the fresh replay directory, while a bad header or a cycle
        # can still fail before either Lean dependency tree is compiled.
        names = build_extensions.inventory(("flow_audit", "models"))
        deps = build_extensions.graph(names, include_local=True)
        self.assertTrue(names.keys() <= deps.keys())
        levels = build_extensions.priorities(deps)
        for unit, parents in deps.items():
            for parent in parents:
                self.assertGreater(levels[parent], levels[unit], (unit, parent))

    def test_unrecognized_header(self):
        for text in ["import A trailing", "import", "import A\n/- open"]:
            with self.assertRaises(ValueError):
                list(build.imports(text))


class ProfileBoundary(unittest.TestCase):
    def test_reviewed_interfaces_are_pinned(self):
        interfaces = set(flow_audit.INTERFACES)
        self.assertTrue({"Test262TypedRelativeState", "Test262TypedSortStableGrade"} <= interfaces)
        self.assertTrue({"Test262ArrayIncludesSyntax", "Test262ArraySortPairCompare",
                         "Test262ArrayRatingsBlocks", "Test262MathExactArguments"} <= interfaces)
        self.assertFalse(interfaces - set(build.pinned_targets()))

    def test_arithmetic_leak_names_only_direct_consumers(self):
        edges = {"Test262CompoundNumbers": set(), "Client": {"Unexpected"},
                 "Unexpected": {"Test262CompoundNumbers"}}
        with self.assertRaisesRegex(ValueError, "arithmetic boundary imported by Unexpected$"):
            flow_audit.check_profile({}, edges, {}, edges)

    def test_reviewed_arithmetic_is_private(self):
        old = {"Test262CompoundNumbers": flow_audit.OLD, "Private": "v1",
               "Syntax": build.PINNED_SYNTAX}
        now = {"Test262CompoundNumbers": flow_audit.WRAPPER, "Private": "v1",
               "Syntax": build.VERIFIER_SYNTAX, "NumberArithmetic": "current"}
        active = {"NumberArithmetic": "current"}
        flow_audit.check_profile(now, active, old)
        for full, deps, pinned in [
            (now, {**active, "Syntax": build.VERIFIER_SYNTAX}, old),
            (now, active, {**old, "Syntax": "changed"}),
            ({**now, "Syntax": "changed"}, active, old),
            ({}, {}, old),
        ]:
            with self.assertRaisesRegex(ValueError, "syntax boundary"):
                build.check_syntax(full, deps, pinned)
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
