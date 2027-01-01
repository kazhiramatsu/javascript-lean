"""Source-level controls independent of the execution theorem generator."""
from collections import Counter
from pathlib import Path
import re
import tempfile
import unittest

from audit_risks import _clause, _check_intro
import audit_decls
import audit_rules


def positions(lines, form):
    items = [(m[1], index) for index, line in enumerate(lines, 1)
             if (m := re.match(form + r"(red_[\w']+) ", line))]
    if len(items) != 938 or len(dict(items)) != 938:
        raise ValueError("duplicate or incomplete declarations")
    return dict(items)


def compare(ref, intro, parameter, *, opened=False):
    rules = positions(ref, r"  \| ")
    theorems = positions(intro, "theorem ")
    if list(rules) != list(theorems):
        raise ValueError("declaration order")
    if opened:
        if any("Derives " in line for line in intro):
            raise ValueError("closed judgment in an open theorem")
        intro = [line.replace("Open cfg need ", "Derives cfg ") for line in intro]
    for k, i in rules.items():
        _check_intro(intro, theorems[k], k, _clause(ref, i, k, parameter), parameter)


class Controls(unittest.TestCase):
    def test_variants(self):
        for relation, variant, param in (
                ("JRules", "JIntro", "m"), ("JTyped", "JTIntro", "cfg"),
                ("JExecution", "JExecutionIntro", "cfg"), ("JExecution", "JOpenIntro", "cfg")):
            with self.subTest(name=variant):
                ref = Path(relation + ".lean").read_text().splitlines()
                theorem = Path(variant + ".lean").read_text().splitlines()
                opened = variant == "JOpenIntro"
                compare(ref, theorem, param, opened=opened)
                first = positions(theorem, "theorem ")["red_javascript_intro"] - 1
                with tempfile.TemporaryDirectory() as folder:
                    file = Path(folder) / (variant + ".lean")
                    for offset, old, new in [(0, "v0", "v1"), (1, "(h0", "(h2"),
                                             (2, "v4", "v5"), (3, "d0 d1", "d1 d0")]:
                        damaged = theorem.copy()
                        line = damaged[first+offset]
                        self.assertIn(old, line)
                        damaged[first+offset] = line.replace(old, new, 1)
                        file.write_text("\n".join(damaged))
                        with self.assertRaisesRegex(ValueError, "theorem differs"):
                            compare(ref, file.read_text().splitlines(), param, opened=opened)

    def test_changed_set(self):
        original = Path("JTyped.lean").read_text().splitlines()
        execution = Path("JExecution.lean").read_text().splitlines()
        old = positions(original, r"  \| ")
        new = positions(execution, r"  \| ")
        diff = {k for k in old if _clause(original, old[k], k, "cfg")
                != _clause(execution, new[k], k, "cfg")}
        self.assertEqual(diff, audit_rules.table("repairs.csv").keys())
        self.assertEqual(len(diff), 21)

    def test_missing_proof_or_wrong_name(self):
        names = audit_decls.manual()
        self.assertEqual(len(Counter(names)), len(names))
        for bad in [names[1:], names + [names[0]], names[:-1] + [names[-1] + "_wrong"]]:
            with self.assertRaises(ValueError):
                audit_decls.exact(lambda _: bad, "counterexample", names)


if __name__ == "__main__":
    unittest.main()
