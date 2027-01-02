"""Small positive and mutation controls for the call-site ledger."""
import tempfile
import unittest
from collections import Counter
from pathlib import Path

import calls


class Sites(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = calls.check()
        cls.source = Path("JTyped.lean").read_text()

    def test_coverage(self):
        observed = Counter((r["family"], r["constructor"], r["function"])
                           for r in self.rows if r["origin"] == "explicit")
        expected = calls.explicit_counts(self.source)
        self.assertEqual(len(expected), 938)
        self.assertEqual(observed, Counter({(*key, f): n for key, names in expected.items()
                                            for f, n in names.items()}))
        self.assertEqual({r["constructor"] for r in self.rows}, {k for _, k in expected})
        self.assertEqual([r["function"] for r in calls.table("unused-calls.csv")], ["parse_3"])

    def test_paths_and_resolved_types(self):
        rule = "red_spec_create_arguments_object_2_strict"
        strict = [r for r in self.rows if r["constructor"] == rule and r["premise"] == "2"]
        self.assertEqual([(r["path"], r["function"], r["status"]) for r in strict], [
            ("2", "attributes_accessor_intro_4", "proved"),
            ("2", "attributes_accessor_of_1", "open"),
            ("2.3", "false_0", "open"),
            ("2.4", "false_0", "open"),
        ])
        self.assertEqual({r["constructor"] for r in self.rows if r["proof"]}, set(calls.STRICT))
        self.assertEqual({r["function"] for r in self.rows if r["symbol"] == "apply"},
                         {"apply_2", "apply_3", "alt0", "alt1", "alt2"})
        self.assertEqual({r["function"] for r in self.rows if r["symbol"] == "++"},
                         {"sym41", "alt3"})
        intro = {r["path"]: r["type_args"] for r in self.rows
                 if r["constructor"] == "red_javascript_intro" and r["premise"] == "4"}
        self.assertEqual((intro["3.2"], intro["3.4"]), ("a=.t_object_loc", "a=.t_value"))
        negated = next(r for r in self.rows if r["constructor"] == "red_stat_abort"
                       and r["function"] == "abort_intercepted_stat_1")
        self.assertEqual((negated["premise"], negated["path"]), ("3", "1.1"))

    def test_expansion(self):
        expanded = [r for r in self.rows if r["origin"] == "elaboration"]
        self.assertEqual(Counter(r["symbol"] for r in expanded),
                         {"asType": 2, "value": 2, "int": 1, "@nil": 1, "@specret_out": 1})
        self.assertTrue(all(r["pre_path"] and r["pre_path"] == r["path"] for r in expanded))
        # v3 in the untyped source is a type variable. The rewrite's transient
        # placeholder "value" must not count as an actual type token.
        self.assertEqual([r["symbol"] for r in expanded if r["constructor"] == "red_spec_abort"],
                         ["@specret_out"])

    def test_bad_copies(self):
        # Each mutation is independent and only touches a temporary copy.
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "calls.csv"
            source = Path("calls.csv").read_text()
            for case, mutation in [
                ("omission", source[:source.rstrip().rfind("\n") + 1]),
                ("wrong theorem", source.replace(calls.SITE, calls.SITE + "_typo", 1)),
                ("reordered", source.replace("Family00,1,guard", "Family00,2,guard", 1)),
                ("duplicate", source + source.splitlines(keepends=True)[1]),
            ]:
                with self.subTest(case=case):
                    self.assertNotEqual(source, mutation)
                    path.write_text(mutation)
                    with self.assertRaises(ValueError):
                        calls.compare(path, self.rows)
            rules = Path(d) / "rules.csv"
            rules.write_text(Path("rules.csv").read_text().replace("guard;expr;prog", "guard;prog;expr", 1))
            with self.assertRaisesRegex(ValueError, "premise_order"):
                calls.scan(self.source, rules=calls.table(rules))

    def test_theorem_cannot_move_across_guards(self):
        rule = next(r for r in calls.table("rules.csv") if r["constructor"] == "red_spec_function_bind_8")
        _, exprs, _ = next(t for t in calls.constructors(self.source) if t[1][0] == rule["constructor"])
        exprs[2].reverse()
        with self.assertRaisesRegex(ValueError, "accessor guards"):
            calls.check_site(exprs)
        exprs[2].reverse()
        exprs[2][1][2][-1] = ["F.true_0"]
        with self.assertRaisesRegex(ValueError, "accessor guards"):
            calls.check_site(exprs)

    def test_box_guard(self):
        rule = "      Family32 cfg (.expr v0 v4 (F.spec_construct_string_2_1"
        self.assertEqual(self.source.count(rule), 1)
        check = "      (canonicalStringBox v6 v7) →\n"
        self.assertEqual(calls.scan(self.source.replace(rule, check + rule)), self.rows)
        for wrong in ("v7 v6", "v6 v5", "v6", "(F.lit1) v7", "v6 v7 v0"):
            with self.assertRaises(ValueError):
                calls.scan(self.source.replace(rule, check.replace("v6 v7", wrong) + rule))

    def test_completion_guard(self):
        rule = "      Family32 cfg (.expr v0 v2 (F.spec_call_array_proto_push_6_2"
        self.assertEqual(self.source.count(rule), 1)
        check = "      (normalCompletion v4) →\n"
        self.assertEqual(calls.scan(self.source.replace(rule, check + rule)), self.rows)
        for wrong in ("v0", "v3", "v4 v4", "(F.res_empty_0)", "(F.res_normal_1 v3)"):
            with self.assertRaises(ValueError):
                calls.scan(self.source.replace(rule, check.replace("v4", wrong) + rule))

    def test_checked_accessors(self):
        intro = "      (v3 = (F.descriptor_intro_6 (F.None_0) (F.None_0) "
        loc = "      (∃ i, v6.val = Concrete.loc i) →\n"
        self.assertEqual(self.source.count(intro), 2)
        revised = self.source.replace(intro, loc + intro)
        self.assertEqual(calls.scan(revised), self.rows)
        for bad in ("v0.val = Concrete.loc i", "v6.val = Concrete.loc 0",
                    "v6.val = (F.undefined_0)", "v6.val ≠ Concrete.loc i"):
            with self.assertRaisesRegex(ValueError, "red_expr_object_3_get"):
                calls.scan(revised.replace("v6.val = Concrete.loc i", bad, 1))

    def test_alternate_relation(self):
        # New guards cannot obtain a fabricated Coq premise number. Input
        # guards over external predicates don't count as F invocations.
        pure = "      Family00 cfg (.stat v0 v1 v2 v3) []"
        guard = "      Family30 cfg (.expr v0 v1 (F.spec_call_array_is_array_2_3_1 v2) (F.out_ter_2 v0 (F.false_0))) []"
        result = "(F.prealloc_bool_proto_to_string_0) v2 v3) v5) []"
        source = self.source.replace(pure, "      (canPropagate v2) →\n" + pure)
        source = source.replace(guard, "      (v2 ≠ (F.lit7)) →\n" + guard)
        source = source.replace(result, result.replace("v5", "(F.out_ter_2 v0 (F.value_prim_1 (F.prim_string_1 v4)))"))
        before = "      (holds (F.attributes_data_writable_1 v7)) →\n      Family16"
        source = source.replace(before, "      (holds (F.sym48 v3 v4)) →\n" + before)
        source = source.replace("      ((F.type_of_1 v2) ≠ (F.type_object_0)) →\n"
                                "      ((F.type_of_1 v2) ≠ (F.type_null_0)) →\n      Family24",
                                "      (Guard.prototype v2.val = some false) →\n      Family24")
        changed = calls.scan(source)
        self.assertEqual([(r["constructor"], r["function"]) for r in changed if r["premise"] == "extra1"],
                         [("red_spec_object_define_own_prop_array_3g_to_h", "sym48"),
                          ("red_spec_call_array_is_array_3", "lit7")])
        numbering = {r["function"]: r["premise"] for r in changed
                     if r["constructor"] == "red_spec_object_define_own_prop_array_3g_to_h"}
        self.assertEqual(numbering["attributes_data_writable_1"], "1")
        self.assertEqual(numbering["spec_object_define_own_prop_array_3h_i_6"], "2")
        replaced = [r["premise"] for r in changed
                    if r["constructor"] == "red_spec_call_object_object_create_1_not_object"]
        self.assertEqual(set(replaced), {"0", "3"})
        ret = [r["function"] for r in changed if r["constructor"] == "red_spec_call_bool_proto_to_string_bool"
               and r["role"] == "conclusion" and r["origin"] == "explicit" and r["slot"] == "result"]
        self.assertEqual(ret, ["out_ter_2", "value_prim_1", "prim_string_1"])
        with self.assertRaisesRegex(ValueError, "guard count"):
            calls.scan(source, revised=False)


if __name__ == "__main__":
    unittest.main()
