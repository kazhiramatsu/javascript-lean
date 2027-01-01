"""Controls independent of the Lean term generator's proof selection."""
import re
import tempfile
import unittest
from collections import Counter
from pathlib import Path

import calls
import sites_proofs as sites
import sites_repair
import sites_visible
import sites_plain
import sites_reach
import sites_edits
import sites_arguments
import sites_dispatch
import sites_composition


class Safety(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = calls.table("calls.csv")
        cls.indexes = sites.check()

    def test_partition(self):
        local = self.indexes["sites-local.csv"]
        conditional = self.indexes["sites-conditional.csv"]
        represented = self.indexes["sites-representation.csv"]
        entered = self.indexes["sites-entry.csv"]
        remaining = self.indexes["sites-open.csv"]
        inherited = [r for r in self.rows if r["proof"]]
        all_rows = local + conditional + represented + entered + remaining + inherited
        self.assertEqual(Counter(map(sites.key, all_rows)), Counter(map(sites.key, self.rows)))
        original = {sites.key(r): r for r in self.rows}
        for r in all_rows:
            self.assertEqual(r["goal"], original[sites.key(r)]["goal"])
        self.assertTrue(all(r["status"] == "proved" for r in local))
        self.assertTrue(all(r["status"] == "conditional" for r in conditional + represented + entered))
        self.assertTrue(all(r["status"] == "open" for r in remaining))
        summary = self.indexes["sites-summary.csv"]
        tally = Counter(r["constructor"] for r in self.rows)
        self.assertEqual(tally, {r["constructor"]: int(r["count"]) for r in summary})

    def test_hypotheses(self):
        order = {r["constructor"]: r["premise_order"].split(";") for r in calls.table("rules.csv")}
        lines = {}
        for r in (self.indexes["sites-local.csv"] + self.indexes["sites-conditional.csv"]
                  + self.indexes["sites-representation.csv"] + self.indexes["sites-entry.csv"]):
            path = Path(r["module"] + ".lean")
            if path not in lines:
                lines[path] = path.read_text().splitlines()
            header = lines[path][int(r["lean_line"]) - 1]
            self.assertTrue(header.startswith("theorem " + r["proof"].split(".")[-1] + " "))
            self.assertTrue(header.endswith(" : " + r["goal"] + " :="))
            dependencies = re.findall(r"\(([gidre]\d+) : ", header)
            self.assertEqual(";".join(dependencies), r["assumptions"])
            kinds = set(dep[0] for dep in dependencies)
            expected = next((tier for t, tier in (("e", "Entry"), ("r", "Representation"), ("d", "Child"),
                             ("i", "Input"), ("g", "Guard")) if t in kinds), "Closed")
            self.assertEqual(expected, r["basis"])
            for dep in dependencies:
                idx = int(dep[1:])
                if dep[0] in ("i", "r", "e"):
                    self.assertIn(idx, [1, 2, 3])
                else:
                    self.assertEqual(dep[0] == "g", order[r["constructor"]][idx-1] == "guard")
                    if r["role"] == "conclusion":
                        self.assertEqual("result", r["slot"])
                    else:
                        self.assertLess(idx, int(r["premise"]))

    def test_execution_order_and_scope(self):
        executions = self.indexes["sites-execution.csv"]
        rows = calls.scan(Path("JExecution.lean"))
        self.assertEqual(len(executions), 6519)
        old = {sites.key(r) for r in self.rows}
        current = {sites.key(r) for r in executions}
        self.assertEqual((len(old - current), len(current - old)), (18, 12))
        self.assertEqual(Counter(r["basis"] for r in executions),
                         {"Original": 5, "Closed": 2134, "Guard": 274, "Child": 308,
                          "Entry": 22, "Input": 2658, "Parser": 3, "Open": 1115})
        proved = {r["proof"] for r in self.indexes["sites-repairs.csv"]}
        self.assertTrue(proved <= {r["proof"] for r in executions})
        modules = {}
        for row, use in zip(rows, executions, strict=True):
            self.assertEqual(use["scope"], "JExecution")
            for col in sites.CALL_COLUMNS:
                self.assertEqual(row[col], use[col])
            if use["status"] == "open":
                self.assertFalse(use["proof"])
                self.assertTrue(use["support"])
                self.assertEqual(bool(use["failure"]), use["role"] == "guard")
                continue
            self.assertFalse(use["support"] or use["failure"])
            if use["module"] not in modules:
                modules[use["module"]] = Path(use["module"] + ".lean").read_text().splitlines()
            i = int(use["lean_line"]) - 1
            header, body = modules[use["module"]][i:i+2]
            self.assertTrue(header.startswith("theorem " + use["proof"].split(".")[-1]))
            self.assertNotIn("Earlier cfg", header + body)
            if use["basis"] == "Child":
                self.assertIn("Previous cfg", header)
                self.assertEqual(use["status"], "conditional")
            if use["module"] == "JSiteExecution":
                self.assertTrue(header.endswith(" : " + use["goal"] + " :="))
                self.assertEqual("previousAnswer" in body, use["basis"] == "Child")
        self.assertTrue(all(r["proof"] for r in executions if sites.key(r) not in old))
        self.assertEqual(Counter(r["boundary"] for r in executions if r["status"] == "open"),
                         {"inversion": 878, "after_true": 162, "matched_iff": 69, "clean_domain_iff": 6})
        self.assertFalse(any(r["boundary"] == "accepted_failure" for r in executions))

    def test_visible_transfer(self):
        rows = self.indexes[sites_visible.TABLE]
        rules = calls.table("rules.csv")
        self.assertEqual(len(rows), 938)
        self.assertEqual(Counter(r["result"] for r in rows),
                         dict(return_child=712, construct=223, abort=1, disabled=2))
        self.assertEqual({r["constructor"] for r in rows if r["result"] == "disabled"},
                         {"red_spec_construct_implementation", "red_spec_call_implementation"})
        self.assertEqual(len(set(r["proof"] for r in rows)), 40)
        count = 0
        for r, original in zip(rows, rules, strict=True):
            self.assertEqual(r["constructor"], original["constructor"])
            self.assertEqual(r["source_order"], original["premise_order"])
            self.assertEqual(r["proof"], sites_visible.NS + ".transfer" + r["family"])
            allowed = {"i1", "i2", "i3"}
            if r["restriction"] == "ordinary":
                allowed.add("e3")
            if r["restriction"] == "parser":
                allowed.add("table")
            facts = iter(filter(None, r["ordered_inputs"].split(";")))
            children = 0
            for label in filter(None, r["revised_order"].split(";")):
                if label.startswith("d"):
                    children += 1
                    for slot in ("1", "2", "3"):
                        position, evidence = next(facts).split("=")
                        self.assertEqual(position, label[1:] + "." + slot)
                        self.assertLessEqual(set(filter(None, evidence.split("+"))), allowed)
                        count += 1
                allowed.add(label)
            self.assertEqual(str(children), r["children"])
            self.assertIsNone(next(facts, None))
            self.assertLessEqual(set(filter(None, r["result_uses"].split(";"))), allowed)
        self.assertEqual(count, 3060)

    def test_visible_conditions(self):
        rows = {r["constructor"]: r for r in self.indexes[sites_visible.TABLE]}
        self.assertEqual({n for n, r in rows.items() if r["restriction"] == "ordinary"},
                         {"red_spec_to_boolean", "red_spec_to_descriptor_1c",
                          "red_spec_to_descriptor_2c", "red_spec_to_descriptor_4c"})
        self.assertEqual({n for n, r in rows.items() if r["restriction"] == "parser"},
                         {"red_spec_call_global_eval_1_string_parse"})
        for side in ("get", "set"):
            r = rows["red_expr_object_3_" + side]
            self.assertEqual(r["revised_order"], "gextra1;g1;d2")
            self.assertIn("2.3=g1+gextra1+i3", r["ordered_inputs"])
        self.assertIn("5.3=d4+g2+i1", rows["red_javascript_intro"]["ordered_inputs"])

    def test_visible_does_not_assume_future_evidence(self):
        prior = {"i1", "g1", "d2"}
        sites_visible.supported(sites.Fact("(f d2 i1)", frozenset({"i1", "d2"})), prior, "ok")
        for future in ("d3", "gextra1", "e3", "scope", "table"):
            with self.assertRaises(ValueError):
                sites_visible.supported(sites.Fact(f"(f {future})"), prior, "hidden")
        for wrong in ("r3", "d4", "result"):
            with self.assertRaises(ValueError):
                sites_visible.supported(sites.Fact("x", frozenset({wrong})), prior, "listed")

    def test_plain_transfers(self):
        rows = self.indexes[sites_plain.TABLE]
        self.assertEqual(len(rows), 938)
        self.assertEqual(len({r["proof"] for r in rows}), 40)
        self.assertEqual({r["constructor"] for r in rows if r["scope"] == "projected"},
                         set(sites_visible.SPECIAL))
        self.assertEqual([r["constructor"] for r in rows if r["parser"] == "external"],
                         ["red_spec_call_global_eval_1_string_parse"])
        slots = 0
        for r, visible in zip(rows, self.indexes[sites_visible.TABLE], strict=True):
            for key in ("family", "constructor", "source_order", "revised_order"):
                self.assertEqual(r[key], visible[key])
            self.assertEqual(r["proof"], sites_plain.NS + ".transfer" + r["family"])
            available = {"entry", "before"}
            if r["parser"]:
                available.add("table")
            evidence = iter(r["sources"].split(";"))
            for label in filter(None, r["revised_order"].split(";")):
                if label.startswith("d"):
                    for position in ("1", "2", "3"):
                        where, deps = next(evidence).split("=")
                        self.assertEqual(where, label[1:] + "." + position)
                        self.assertLessEqual(set(filter(None, deps.split("+"))), available)
                        slots += 1
                available.add(label)
            where, deps = next(evidence).split("=")
            self.assertIsNone(next(evidence, None))
            self.assertEqual(where, "disabled" if visible["result"] == "disabled" else "result")
            self.assertLessEqual(set(filter(None, deps.split("+"))), available)
        self.assertEqual(slots, 3060)

    def test_store_coverage_and_order(self):
        rows = self.indexes[sites_reach.TABLE]
        self.assertEqual(Counter(r["kind"] for r in rows),
                         {"forward": 713, "return": 219, "abort": 4, "disabled": 2})
        self.assertEqual(sum(int(r["inputs"]) for r in rows), 1020)
        self.assertEqual(sum("allocation" in r["steps"].split(";") for r in rows), 19)
        self.assertEqual({r["constructor"] for r in rows if "object_write_3" in r["steps"].split(";")},
                         {"red_spec_arguments_object_map_8_cons", "red_spec_call_object_object_create_2",
                          "red_spec_call_object_prevent_extensions_object"})
        deletions = [r for r in rows if "env_record_binds_3" in r["steps"].split(";")]
        self.assertEqual([r["constructor"] for r in deletions], ["red_spec_env_record_delete_binding"])
        self.assertEqual(deletions[0]["sources"], "input2=before2+g1+origin;answer=d2")
        for r, plain in zip(rows, self.indexes[sites_plain.TABLE], strict=True):
            for key in ("family", "constructor", "source_order", "revised_order"):
                self.assertEqual(r[key], plain[key])
            self.assertEqual(r["proof"], sites_reach.NS + ".transfer" + r["family"])
            available = {"entry", "origin"}
            evidence = iter(r["sources"].split(";"))
            count = 0
            for label in filter(None, r["revised_order"].split(";")):
                if label.startswith("d"):
                    count += 1
                    i = label[1:]
                    available.add("before" + i)
                    key, deps = next(evidence).split("=")
                    self.assertEqual(key, "input" + i)
                    self.assertLessEqual(set(filter(None, deps.split("+"))), available)
                    available.add("clean" + i)
                available.add(label)
            self.assertEqual(count, int(r["inputs"]))
            key, deps = next(evidence).split("=")
            self.assertEqual(key, "disabled" if r["kind"] == "disabled" else "answer")
            self.assertIsNone(next(evidence, None))
            self.assertLessEqual(set(filter(None, deps.split("+"))), available | {"result"})

    def test_edits_are_postconditions_only(self):
        rows = self.indexes[sites_edits.TABLE]
        names = {"object_set_property_5": 12, "object_rem_property_4": 1,
                 "object_heap_set_extensible_4": 2}
        self.assertEqual(Counter(r["function"] for r in rows), names)
        self.assertEqual(len({r["constructor"] for r in rows}), 14)
        guards = [g for g in self.indexes["sites-execution.csv"] if g["function"] in names]
        source = Path("JSiteDataCases.lean").read_text().splitlines()
        for r, guard in zip(rows, guards, strict=True):
            self.assertEqual(guard["goal"], "Safe " + r["guarded"])
            self.assertEqual((r["constructor"], r["premise"]), (guard["constructor"], guard["premise"]))
            self.assertEqual((guard["role"], guard["path"], guard["boundary"]), ("guard", "1", "after_true"))
            if r["constructed"]:
                self.assertLess(int(r["constructed"]), int(r["premise"]))
            line = source[int(r["lean_line"]) - 1]
            self.assertTrue(line.startswith("theorem " + r["proof"].split(".")[-1] + " "))
        self.assertEqual(Counter(r["exact"] for r in rows if r["exact"]),
                         {"Value v0.val v4.val": 1, "Value v0.val v5.val": 1, "Name v5.val": 1})
        self.assertEqual({r["lemma"] for r in rows if r["requires"]}, {"define_new", "define_write"})
        chain = [r for r in rows if r["constructor"] == "red_spec_call_array_new_single_not_prim_number"]
        self.assertEqual([(r["before"], r["after"]) for r in chain], [("v0", "v1"), ("v1", "v2")])

    def test_edit_rejects_reordered_inputs(self):
        ledger = self.indexes["sites-execution.csv"]
        guards = [r for r in ledger if r["function"] in sites_edits.FUNCTIONS]
        with self.assertRaisesRegex(ValueError, "does not match the guard"):
            sites_edits.build(sites, [guards[1], guards[0], *guards[2:]])

    def test_store_rejects_late_answers_and_unjustified_updates(self):
        plan = sites_reach.Plan(sites, "probe", type("Facts", (), {"leaves": {}}), {}, {})
        plan.allowed.add("before4")
        plan.trace("input4", "p4.1.2.2")
        self.assertEqual(plan.sources, ["input4=before4"])
        for term in ("result", "d4", "gextra1", "p4.2.1", "p4.2.2", "p5.1"):
            with self.assertRaises(ValueError):
                plan.trace("input4", term)
        arbitrary = sites.Expr("op", [sites.Expr(v, []) for v in ("s", "l", "val")], "object_write_3")
        with self.assertRaisesRegex(ValueError, "unjustified object update"):
            plan.state(arbitrary)
        s, l, k, e = [sites.Expr(v, []) for v in ("s", "l", "k", "env")]
        continuation = sites.Expr("continuation", [l, k, e], "spec_env_record_delete_binding_1_3")
        with self.assertRaisesRegex(ValueError, "missing environment lookup"):
            plan.admitted(s, continuation, "p4.1.2.2")
        lookup = sites.Expr("lookup", [s, l, e], "env_record_binds_3")
        plan.accept(sites.Expr("read", [lookup], kind="holds"), "g1")
        self.assertEqual(plan.admitted(s, continuation, "p4.1.2.2"), "(admittedDelete k g1 p4.1.2.2)")
        with self.assertRaisesRegex(ValueError, "missing environment lookup"):
            plan.admitted(sites.Expr("otherState", []), continuation, "p4.1.2.2")

    def test_plain_box_needs_the_canonical_guard(self):
        rows = {r["constructor"]: r for r in self.indexes[sites_plain.TABLE]}
        box = rows["red_spec_construct_string_2"]
        self.assertIn("gextra1", box["sources"])
        self.assertIn("box", box["transfers"].split(";"))
        text = Path("JExecution.lean").read_text()
        guard = "      (canonicalStringBox v6 v7) →\n"
        self.assertEqual(text.count(guard), 1)
        with tempfile.TemporaryDirectory() as folder:
            f = Path(folder, "JExecution.lean")
            f.write_text(text.replace(guard, ""))
            rejected = {r["constructor"] for _, r, _, _, missing in sites_plain.blocks(sites, f)
                        if missing}
            self.assertEqual(rejected, {"red_spec_construct_string_2"})

    def test_plain_order_control(self):
        plan = sites_plain.Plan(sites, None, {}, "probe")
        plan.record("z1", "unused", "(firstChild prior h4).2")
        for term in ("z1", "d4", "gextra1", "table", "before_scope prior"):
            with self.assertRaises(ValueError):
                plan.trace("4.1", term)
        plan.allowed.add("d4")
        plan.trace("6.1", "z1")
        self.assertEqual(plan.sources, ["6.1=d4"])

    def test_actual_argument_domains(self):
        rows = self.indexes[sites_arguments.TABLE]
        actual = {sites.key(r): r for r in self.indexes["sites-execution.csv"] if r["status"] == "open"}
        self.assertEqual(Counter(map(sites.key, rows)), Counter(actual.keys()))
        self.assertEqual(len({r["proof"] for r in rows}), 988)
        self.assertEqual(Counter(r["binding"] for r in rows), {"": 878, "fresh": 213, "quantified": 24})
        self.assertEqual(sum(not r["earlier"] for r in rows), 1006)
        files = {}
        for r in rows:
            item = actual[sites.key(r)]
            self.assertEqual(item["goal"], r["goal"])
            self.assertEqual(r["status"], "argument_iff")
            if r["module"] not in files:
                files[r["module"]] = Path(r["module"] + ".lean").read_text().splitlines()
            header = files[r["module"]][int(r["lean_line"])-1]
            self.assertTrue(header.startswith("theorem " + r["proof"].split(".")[-1] + " "))
            self.assertTrue(header.endswith(r["goal"] + " ↔ " + " ∧ ".join(
                v + ".val.ok = true" for v in r["variables"].split(";")) + " := by"))
            self.assertEqual(item["failure"], r["failure"])

    def test_actual_argument_order(self):
        rejected = {sites.key(r): r for r in self.indexes["sites-rejected.csv"]}
        context = sites.sites_execution.contexts(Path("JExecution.lean"))
        for r in self.indexes[sites_arguments.TABLE]:
            targets = set(r["variables"].split(";"))
            self.assertTrue(targets <= sites.variable_names(r["goal"]))
            if r["role"] == "conclusion":
                self.assertEqual((r["slot"], r["earlier"], r["failure"]), ("input", "", ""))
                continue
            _, clause = context[r["constructor"]]
            prior = set(filter(None, r["earlier"].split(";")))
            self.assertLessEqual(prior, {"i1", "i2", "i3"} | clause.before[r["premise"]])
            seen = sites.sites_execution.vars_of(clause.inputs)
            for label in clause.before[r["premise"]]:
                seen |= sites.sites_execution.vars_of(clause.conditions[label])
            self.assertTrue(targets.isdisjoint(seen))
            witness = rejected[sites.key(r)]
            self.assertIn(witness["candidate"], targets)
            self.assertEqual(r["binding"], witness["binding"])

    def test_no_assumption_for_old_attribute(self):
        item, = [r for r in self.indexes[sites_arguments.TABLE]
                 if r["constructor"] == "red_spec_object_define_own_prop_6a_accept" and r["premise"] == "3"]
        self.assertEqual(item["variables"], "v1")
        self.assertEqual(item["earlier"], "g1;g2;i1;i3")
        self.assertIn("(replaced v5 v6 g1 g2)", Path(item["module"] + ".lean").read_text())

    def test_choice_projection(self):
        left, right = sites.Expr("v0", []), sites.Expr("v1", [])
        test = sites.Expr("false", [])
        select = sites.Expr("branch", [test, left, right], kind="choose")
        same = sites.Expr("both", [test, left, left], kind="choose")
        self.assertIsNone(sites_arguments.project(select, "v0", "h", {}))
        self.assertIsNone(sites_arguments.project(select, "v1", "h", {}))
        self.assertIn("chosen", sites_arguments.project(same, "v0", "h", {}))

    def test_execution_rejects_stale_guards(self):
        check = sites.sites_execution
        contexts = check.contexts(Path("JExecution.lean"))
        rows = self.indexes["sites-execution.csv"]
        first, = [r for r in rows if r["constructor"] == "red_stat_switch_nodefault_6_normal"
                  and r["premise"] == "extra1" and r["function"] == "res_type_1"]
        base, altered = contexts[first["constructor"]]
        with self.assertRaisesRegex(ValueError, "not earlier"):
            altered.order(first, ["gextra1"])
        with self.assertRaisesRegex(ValueError, "revised premise"):
            altered.support(base, first, {"assumptions": ""})
        # A formerly unconstrained state cannot be chosen freely if a
        # rewrite has begun to consume it in a prior premise.
        candidate, = [r for r in self.indexes["sites-rejected.csv"]
                      if r["constructor"] == "red_spec_call_array_new_single_not_prim_number"
                      and r["function"] == "object_set_property_5" and r["premise"] == "2"]
        _, changed = contexts[candidate["constructor"]]
        changed.candidate(candidate, candidate)
        changed.conditions["gextra1"] = [candidate["candidate"]]
        with self.assertRaisesRegex(ValueError, "revised dependence"):
            changed.candidate(candidate, candidate)
        root = next(r for r in rows if r["boundary"] == "inversion")
        _, rule = contexts[root["constructor"]]
        with self.assertRaisesRegex(ValueError, "self-dependent"):
            rule.order(root, ["i3"])

    def test_patterns_are_not_safety_evidence(self):
        patterns = self.indexes["sites-patterns.csv"]
        roots = [r for r in self.rows if r["slot"] == "input" and r["role"] == "conclusion"
                 and "." not in r["path"]]
        self.assertEqual(Counter(map(sites.key, roots)), Counter(map(sites.key, patterns)))
        for r in patterns:
            self.assertEqual("inversion", r["status"])
            self.assertIn("= .node tag ys ↔ ", r["goal"])
            self.assertTrue(r["goal"].endswith(".all T.ok = true"))
        for r in self.indexes["sites-conditional.csv"] + self.indexes["sites-representation.csv"]:
            if r["role"] == "conclusion" and r["slot"] == "input":
                self.assertIn(".", r["path"])

    def test_lossy_operations_and_registers(self):
        entries = calls.table("totality.csv")
        totals = {r["function"]: r for r in entries}
        index = sites.sites_rep.Projection(calls.signatures(entries))
        state = sites.Expr("s", [])
        arg = sites.Expr("r", [])
        # out_ter stores normal r, so the raw r must not get a projection.
        terminal = sites.Expr("out", [state, arg], "out_ter_2")
        self.assertEqual([x for x, _ in index.children(terminal, totals, "e")], [state])
        # Symmetric examples for the front/back list constructors. The
        # elements are stored but the list argument loses its original tag.
        front = sites.Expr("cons", [arg, state], "sym47")
        back = sites.Expr("snoc", [state, arg], "sym38")
        for expr in (front, back):
            self.assertEqual([x for x, _ in index.children(expr, totals, "e")], [arg])
        # A prior guard for each strict accessor also certifies the Coe.
        coercions = [r for r in self.indexes["sites-local.csv"] if r["constructor"] in calls.STRICT
                     and r["origin"] == "implicit" and r["function"] == "attributes_accessor_of_1"]
        self.assertEqual({r["constructor"] for r in coercions}, set(calls.STRICT))
        self.assertTrue(all(r["assumptions"] == "g1" for r in coercions))

    def test_computed_shapes(self):
        # Getter and setter are both extracted from the same thrower.
        # The descriptor conversion uses the immediately preceding binding.
        local = self.indexes["sites-local.csv"]
        attrs = [r for r in local if r["constructor"] in calls.STRICT
                 and r["function"] == "descriptor_of_attributes_1"]
        self.assertEqual({r["constructor"] for r in attrs}, set(calls.STRICT))
        self.assertTrue(all(r["assumptions"] == "g1;g2" for r in attrs))

        # A clean input supplies a typed name. Later use of a computed
        # string still needs the equality for that specific value.
        names = [r for r in self.indexes["sites-conditional.csv"]
                 if r["constructor"] == "red_spec_make_arg_setter" and r["function"] == "alt3"]
        self.assertEqual(Counter(r["assumptions"] for r in names), {"i3": 1, "g1;i3": 3})
        with self.assertRaises(ValueError):
            malformed = sites.Expr("bad", [], "sym40")
            solver = sites.Solver({"sym40": {"route": "compute"}})
            list(sites.sites_forward.Closure().prove(malformed, solver))

    def test_representation_remainder(self):
        # Zero residual shape assumptions must not weaken the table check.
        self.assertEqual(self.indexes["sites-representation.csv"], [])
        for index in ("local", "conditional", "entry"):
            for row in self.indexes[f"sites-{index}.csv"]:
                self.assertNotRegex(row["assumptions"], r"(?:^|;)r[0-9]+(?:;|$)")
        with tempfile.TemporaryDirectory() as temp:
            ledger = Path(temp, "sites-representation.csv")
            header = Path("sites-local.csv").read_bytes().splitlines()[0] + b"\n"
            ledger.write_bytes(header)
            sites.compare_index(ledger, [])
            for malformed in (b"", header.replace(b"proof", b"claim"), header + b"bogus\n"):
                ledger.write_bytes(malformed)
                with self.assertRaisesRegex(ValueError, "expected header only"):
                    sites.compare_index(ledger, [])
            with self.assertRaisesRegex(ValueError, "unexpected empty"):
                sites.compare_index(Path(temp, "sites-entry.csv"), [])

    def test_variable_collection(self):
        rows = self.indexes["sites-conditional.csv"]
        checks = [r for r in rows if r["function"] in {"prog_vardecl_1", "string_of_propname_1"}]
        self.assertEqual({(r["constructor"], r["premise"], r["assumptions"]) for r in checks},
                         {("red_spec_binding_inst_8", "1", "i3"), ("red_expr_object_1_cons", "1", "i3")})
        # A bare value type still permits a symbol in a raw descriptor.
        x = sites.Expr("v1", [])
        solver = sites.Composition({}, None, sites.sites_forward.Closure(), {x.text: ".t_value"})
        self.assertIsNone(solver.evidence(x))
        self.assertNotIn(x.text, solver.representations)

    def test_typed_inversion(self):
        conditional = self.indexes["sites-conditional.csv"]
        # The terminal operation normalizes r, so no backwards transfer
        # of its representation is available. Has plus cleanliness does
        # suffice to recover r's width before either res_value load.
        reads = [r for r in conditional if r["constructor"] == "red_stat_do_while_2"
                 and r["function"] == "res_value_1"]
        self.assertEqual([r["assumptions"] for r in reads], ["i3", "i3"])
        refs = [r for r in self.indexes["sites-local.csv"]
                if r["constructor"] == "red_spec_ref_put_value_ref_a_2"
                and r["function"] in ("ref_name_1", "ref_strict_1")]
        self.assertEqual([r["assumptions"] for r in refs], ["g1", "g1"])
        # A fresh type derivation by itself contributes no safety fact.
        x = sites.Expr("v1", [])
        solver = sites.Composition({}, None, sites.sites_forward.Closure(),
                                   {x.text: ".t_attributes_accessor"})
        self.assertIsNone(solver.evidence(x))
        self.assertNotIn(x.text, solver.representations)

    def test_constructed_bindings(self):
        rows = self.indexes["sites-bindings.csv"]
        lines = Path("JSiteBindingCases.lean").read_text().splitlines()
        self.assertEqual(Counter(r["function"] for r in rows), {
            "arguments_from_2": 32, "arguments_first_and_rest_2": 2,
            "sym47": 38, "nil_0": 32, "sym42": 2,
        })
        self.assertEqual(34, len({r["constructor"] for r in rows}))
        self.assertEqual(len(rows), len({sites.key(r) for r in rows}))
        remaining = {sites.key(r) for r in self.indexes["sites-open.csv"]}
        for r in rows:
            self.assertEqual(r["assumptions"], "i3")
            self.assertEqual(r["status"], "constructed")
            self.assertEqual(sites.key(r) in remaining, r["function"] != "nil_0")
            definition = lines[int(r["lean_line"]) - 1]
            claim = lines[int(r["lean_line"])]
            self.assertTrue(definition.startswith("theorem " + r["proof"].split(".")[-1] + " "))
            self.assertIn("i3 : ", definition)
            self.assertIn(r["goal"] + " ∧ ", claim)
            self.assertIn("∃ ", claim)
            self.assertIn("(∀ ", claim)
            for v in r["bindings"].split(";"):
                self.assertNotIn(v, sites.variable_names(definition))
                self.assertIn("Safe " + v + " ∧ ", claim)

    def test_binding_repetition_rejected(self):
        x, y = sites.Expr("v1", []), sites.Expr("v2", [])
        pair = sites.Expr("bad", [y, y], "sym42", (".t_value", "(.seq .t_value)"))
        with self.assertRaisesRegex(ValueError, "repeated binding"):
            sites.sites_bindings.bindings(sites.Expr("f", [x, pair], "arguments_first_and_rest_2"))

    def test_postconditions_are_not_forward_proofs(self):
        accepted = self.indexes["sites-accepted.csv"]
        negative = self.indexes["sites-negative.csv"]
        self.assertEqual(len(accepted), 418)
        self.assertEqual(len(set(r["proof"] for r in accepted)), 197)
        self.assertEqual(len(negative), 14)
        self.assertEqual(len(set(r["proof"] for r in negative)), 4)
        pending = {sites.key(r) for r in self.indexes["sites-open.csv"]}
        self.assertEqual(sum(sites.key(r) in pending for r in accepted), 162)
        self.assertEqual(sum(sites.key(r) in pending for r in negative), 6)
        src = {module: Path(module + ".lean").read_text().splitlines()
               for module in ("JSiteAccepted", "JSiteNegativeCases")}
        originals = {sites.key(row): row for row in self.rows}
        seen = set()
        for row in accepted + negative:
            key = sites.key(row)
            self.assertNotIn(key, seen)
            seen.add(key)
            self.assertEqual(row["goal"], originals[key]["goal"])
            self.assertEqual(row["role"], "guard")
            self.assertEqual(row["slot"], "condition")
            line = int(row["lean_line"])
            header, goal = src[row["module"]][line - 1:line + 1]
            self.assertTrue(header.startswith("theorem " + row["proof"].split(".")[-1] + " "))
            self.assertIn(row["condition"], header)
            if row["status"] == "after_true":
                self.assertIn(row["goal"], goal)
                self.assertTrue(row["condition"].startswith("holds (@F."))
                self.assertIn("(g : holds ", header)
            else:
                self.assertEqual(row["status"], "clean_domain_iff")
                self.assertIn("(entry : Invariant.At ", header)
                self.assertIn(" ↔ ", goal)
                self.assertIn(" = no", goal)
                self.assertNotIn(row["constructor"], sites.sites_guards.REPLACED)

    def test_negative_is_not_accepted(self):
        x = sites.Expr("z", [])
        test = sites.Expr("t", [x], "is_callable_2")
        negated = sites.Expr("not t", [test], kind="¬")
        with self.assertRaisesRegex(ValueError, "positive guard"):
            sites.sites_guards.accepted(sites.Solver({}), negated, {"z"})

    def test_strict_and_accessors(self):
        rows = self.indexes["sites-conditional.csv"] + self.indexes["sites-local.csv"]
        strict = [r for r in rows if r["function"] == "funcbody_is_strict_1"]
        self.assertEqual(Counter(sites.key(r) for r in strict),
                         Counter(sites.key(r) for r in self.rows if r["function"] == "funcbody_is_strict_1"))
        annotated, = [r for r in rows if r["function"] == "prog_intro_strictness_1"
                      and r["constructor"] == "red_javascript_intro"]
        self.assertEqual((annotated["premise"], annotated["assumptions"]), ("3", "g2;i1"))
        accessor, = [r for r in rows if r["function"] == "attributes_accessor_intro_4"
                     and r["constructor"] == "red_spec_arguments_object_map_6"]
        self.assertEqual((accessor["basis"], accessor["assumptions"]), ("Closed", ""))
        # The after-bind inputs are known value lists. The array split
        # introduces two witnesses, whose cleanliness is not yet available.
        pending = [r for r in self.indexes["sites-open.csv"] if r["function"] == "LibList_append_2"]
        self.assertEqual({r["constructor"] for r in pending}, {"red_expr_array_1", "red_expr_array_3_none"})

    def test_required_witness_sorts(self):
        witness = sites.sites_witness
        self.assertEqual(len(witness.REQUIRED), 24)
        self.assertTrue(witness.required([".opt", [".opt", ".t_call"]]))
        for sort in [".t_builtin_get_own_prop", ".t_bool", [".opt", ".t_value"],
                     [".seq", ".t_object_loc"], [".pair", ".t_call", ".t_call"]]:
            self.assertFalse(witness.required(sort))
        # This location comes from a negative guard. Do not use the guard
        # or its surrounding disjunction to justify the witness.
        loc, = [r for r in self.indexes["sites-local.csv"]
                if r["constructor"] == "red_spec_function_apply_3" and r["function"] == "value_object_1"]
        self.assertEqual((loc["premise"], loc["assumptions"]), ("1", ""))
        self.assertIn("Witness.total v5 rfl", Path(loc["module"] + ".lean")
                      .read_text().splitlines()[int(loc["lean_line"])])
        get, = [r for r in self.indexes["sites-conditional.csv"]
                if r["constructor"] == "red_spec_object_get" and r["function"] == "object_method_4"]
        self.assertEqual(get["assumptions"], "i1")
        self.assertTrue(any(r["constructor"] == "red_spec_object_get_own_prop"
                            and r["function"] == "object_method_4" for r in self.indexes["sites-open.csv"]))

    def test_candidate_boundary(self):
        rejected = self.indexes["sites-rejected.csv"]
        self.assertEqual(Counter(r["binding"] for r in rejected), {"fresh": 215, "quantified": 24})
        self.assertEqual(len(set(r["proof"] for r in rejected)), 161)
        pending = {sites.key(r): r for r in self.indexes["sites-open.csv"]}
        unmatched = set(pending)
        for r in self.indexes["sites-patterns.csv"]:
            unmatched.discard(sites.key(r))
        for r in self.indexes["sites-repairs.csv"]:
            unmatched.remove(sites.key(r))
        outlines = {}
        for rule, (_, clause, _) in zip(calls.table("rules.csv"), calls.constructors(Path("JTyped.lean")),
                                        strict=True):
            steps = list(calls.schedule(rule, clause))
            goal = steps[-1][-1]
            code = " ".join(map(calls.show, goal[:-1]))
            for i, role, syntax in steps[:-1]:
                if role == "guard":
                    outlines[clause[0], str(i)] = sites.variable_names(code), calls.show(syntax)
                code += " " + calls.show(syntax)
        lines = Path("JSiteRejectedCases.lean").read_text().splitlines()
        for r in rejected:
            key = sites.key(r)
            unmatched.remove(key)
            self.assertEqual(r["status"], "candidate_failure")
            self.assertEqual(r["goal"], pending[key]["goal"])
            self.assertEqual(r["role"], "guard")
            before, current = outlines[key[:2]]
            x, t = r["candidate"], r["type"]
            self.assertIn(x, sites.variable_names(r["goal"]))
            if r["binding"] == "fresh":
                self.assertNotIn(x, before)
            else:
                self.assertIn(f"({x} : E {t})", current)
            line = lines[int(r["lean_line"]) - 1]
            self.assertTrue(line.startswith("theorem " + r["proof"].split(".")[-1]))
            self.assertIn(f"∃ {x} : E {t}, {x}.val.ok = false ∧ ", line)
            self.assertTrue(line.endswith(" ∧ ¬ " + r["goal"] + " := by"))
        self.assertEqual(unmatched, set())
        with self.assertRaisesRegex(ValueError, "overlap or omission"):
            sites.sites_rejected.partition(self.indexes, rejected[1:])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            sites.sites_rejected.partition(self.indexes, rejected + rejected[:1])

    def test_successful_alternatives(self):
        # These are independent of the pre-test ledger. Exhaust all
        # candidate examples and forbid any overlap or late hypothesis.
        rejected = {sites.key(r) for r in self.indexes["sites-rejected.csv"]}
        groups = [self.indexes[k] for k in
                  ("sites-accepted.csv", "sites-negative.csv", "sites-matching.csv", "sites-old-test.csv")]
        seen = Counter(sites.key(r) for group in groups for r in group if sites.key(r) in rejected)
        self.assertEqual(seen, Counter(rejected))
        matches, legacy = groups[-2:]
        self.assertEqual(len(set(r["proof"] for r in matches)), 51)
        self.assertEqual(Counter(r["alternative"] for r in matches),
                         {"root": 44, "2.1": 11, "2": 7, "1.1": 7})
        src = Path("JSiteMatchingCases.lean").read_text().splitlines()
        for r in matches:
            path = r["alternative"]
            self.assertTrue(path == "root" or r["path"].startswith(path + "."))
            i = int(r["lean_line"]) - 1
            lhs, rhs = src[i].split(" ↔ ")
            self.assertTrue(lhs.startswith("theorem " + r["proof"].split(".")[-1] + " "))
            self.assertNotIn("Safe ", lhs)
            self.assertIn(r["goal"], rhs)
            self.assertIn("Matching.attach", src[i+1])
            if path != "root":
                self.assertIn("Matching.cases", src[i+1])
            labels = re.findall(r"\(([gidre]\d+) : ", lhs)
            self.assertEqual(";".join(labels), r["assumptions"])
            for k in labels:
                if k[0] in "gd":
                    self.assertLess(int(k[1:]), int(r["premise"]))
            if "local0" in r["goal"]:
                self.assertIn("Matching.binds", src[i+1])
                self.assertIn("∃ (local0", rhs)
        self.assertEqual([r["function"] for r in legacy], ["value_prim_1", "prim_number_1"])
        self.assertTrue(all(r["constructor"] == "red_spec_call_array_new_single_not_prim_number"
                            and r["status"] == "accepted_failure" for r in legacy))
        self.assertFalse(any(r["constructor"] == legacy[0]["constructor"] and r["premise"] == "1"
                             for r in calls.scan(Path("JExecution.lean"))))

    def test_choice_needs_two_failing_branches(self):
        x, y, test = (sites.Expr(v, []) for v in ("x", "y", "p"))
        choose = sites.Expr("choose p x y", [test, x, y], kind="choose")
        self.assertIsNone(sites.sites_rejected.propagation(choose, "x", {}))
        self.assertIsNone(sites.sites_rejected.propagation(choose, "p", {}))
        self.assertIsNone(sites.sites_rejected.example(".t_object_loc"))
        self.assertIsNone(sites.sites_rejected.example([".opt", ".t_call"]))
        self.assertIsNotNone(sites.sites_rejected.example([".seq", ".t_env_loc"]))

    def test_quantified_witness_is_local(self):
        rows = [r for r in self.indexes["sites-local.csv"] + self.indexes["sites-conditional.csv"]
                if "local0" in r["goal"]]
        self.assertEqual(len(rows), 3)
        self.assertTrue(all(r["constructor"] == "red_expr_call_3" and r["premise"] == "1"
                            and r["role"] == "guard" for r in rows))
        self.assertEqual(Counter(r["assumptions"] for r in rows), {"": 2, "i3": 1})
        for r in rows:
            lines = Path(r["module"] + ".lean").read_text().splitlines()
            self.assertIn("(local0 : E .t_object_loc)", lines[int(r["lean_line"]) - 1])
            self.assertIn("(Witness.total local0 rfl)", lines[int(r["lean_line"])])
        # A following quantifier can reuse the name for a different type.
        solver = sites.Solver({})
        x = sites.Expr("local0", [])
        def try_scope(t):
            return sites.scoped(x, [["local0", ":", "E", t]], solver)
        self.assertIsNotNone(try_scope(".t_object_loc"))
        self.assertIsNone(try_scope(".t_bool"))
        self.assertEqual(solver.known, {})
        solver.offer(x, sites.Fact("previous"))
        self.assertIsNone(try_scope(".t_bool"))

    def test_slot_width_after_first_matching_read(self):
        name = "red_spec_construct_string_2"
        rows = [r for r in self.indexes["sites-local.csv"]
                if r["constructor"] == name and r["function"].endswith("__1")]
        self.assertEqual({r["function"] for r in rows},
                         {"object_class__1", "object_extensible__1", "object_prim_value__1",
                          "object_get_own_prop__1"})
        self.assertTrue(all(r["basis"] == "Guard" and r["assumptions"] in ("g1", "g2") for r in rows))
        self.assertTrue(any(r["constructor"] == name and r["function"] == "object_proto__1"
                            and r["premise"] == "1" for r in self.indexes["sites-open.csv"]))

    def test_successful_boolean_and_option_payloads(self):
        # Interpreting a Boolean must not assume that the call testing it
        # will eventually succeed. Only the preceding equality is needed.
        string, = [r for r in self.indexes["sites-local.csv"]
                   if r["constructor"] == "red_spec_call_bool_proto_to_string_bool"
                   and r["function"] == "convert_bool_to_string_1"]
        self.assertEqual((string["premise"], string["assumptions"]), ("2", "g1"))
        conditional = self.indexes["sites-conditional.csv"]
        reads = [r for r in conditional if r["function"] == "attributes_data_intro_all_true_1"
                 and r["constructor"].startswith("red_spec_from_descriptor")]
        self.assertEqual({r["constructor"] for r in reads},
                         {"red_spec_from_descriptor_1_data", "red_spec_from_descriptor_2_data",
                          "red_spec_from_descriptor_1_accessor", "red_spec_from_descriptor_3_accessor",
                          "red_spec_from_descriptor_4",
                          "red_spec_from_descriptor_5"})
        self.assertTrue(all(r["assumptions"] == "i3" for r in reads))
        defaults = [r for r in conditional + self.indexes["sites-local.csv"]
                    if r["function"] == "unsome_default_2"]
        self.assertEqual({r["constructor"]: r["assumptions"] for r in defaults},
                         {"red_spec_object_default_value_1_default": "",
                          "red_spec_env_record_create_mutable_binding": "i3"})
        self.assertEqual(Counter(sites.key(r) for r in defaults),
                         Counter(sites.key(r) for r in self.rows if r["function"] == "unsome_default_2"))

    def test_heap_operands(self):
        tracked = {"object_alloc_2", "object_write_3", "env_record_write_decl_env_5",
                   "prealloc_native_error_proto_1"}
        discharged = [r for n in ("local", "conditional") for r in self.indexes[f"sites-{n}.csv"]
                      if r["function"] in tracked]
        self.assertEqual(Counter(r["function"] for r in discharged),
                         Counter(r["function"] for r in self.rows if r["function"] in tracked))
        # This particular object_write no longer needs a shape assumption
        # about the starting state. Its first two guards provide the operands.
        update, = [r for r in discharged if r["constructor"] ==
                   "red_spec_call_object_prevent_extensions_object"]
        self.assertEqual((update["premise"], update["assumptions"]), ("3", "g1;g2"))
        declarations = [r for r in discharged if r["function"] == "env_record_write_decl_env_5"]
        self.assertEqual(len(declarations), 4)
        self.assertTrue(all(r["basis"] == "Input" for r in declarations))
        # Typed keys say nothing about allocation or a post-state argument.
        self.assertTrue(any(r["function"] == "object_set_property_5"
                            for r in self.indexes["sites-open.csv"]))

    def test_apply_overloads(self):
        rows = [r for r in self.indexes["sites-conditional.csv"] if r["symbol"] == "apply"]
        self.assertEqual(Counter(r["function"] for r in rows),
                         {"apply_2": 1, "apply_3": 1, "alt0": 2, "alt1": 1, "alt2": 2})
        self.assertTrue(all(r["basis"] == "Input" and
                            r["assumptions"] in {"g1;i3", "g2;i3", "i3"} for r in rows))
        for row in rows:
            body = Path(row["module"] + ".lean").read_text().splitlines()[int(row["lean_line"])]
            self.assertIn("(" + sites.sites_forward.APPLICATIONS[row["function"]] + " ", body)
        for file in ("sites-open.csv", "sites-representation.csv"):
            self.assertFalse(any(r["function"] in {"apply_2", "apply_3", "alt0", "alt1", "alt2"}
                                 for r in self.indexes[file]))

    def test_conversion_at_entry(self):
        calls = [r for r in self.indexes["sites-entry.csv"] if r["constructor"] == "red_spec_to_boolean"]
        conversion, = [r for r in calls if r["role"] == "guard"]
        self.assertEqual((conversion["symbol"], conversion["assumptions"]), ("convert_value_to_boolean", "e3"))
        results = [r for r in calls if r["slot"] == "result"]
        self.assertEqual(len(results), 5)
        self.assertTrue(all(r["assumptions"].startswith("e3;g1") for r in results))
        self.assertFalse(any(r["slot"] == "input" for r in calls))

    def test_disjunctions_before_child(self):
        cases = {
            "red_spec_object_put_3_data_object": {
                "descriptor_intro_6": "i3", "spec_object_define_own_prop_4": "g1;i3",
                "spec_object_put_5_1": "d2;g1;i2;i3"},
            "red_spec_binding_inst_formal_params_non_empty": {
                "spec_binding_inst_formal_params_1_7": "d2;g1;i1;i2;i3"},
            "red_spec_call_object_freeze_3": {
                "full_descriptor_some_1": "g1;i3", "spec_call_object_freeze_4_4": "g1;i3"},
        }
        for name, expected in cases.items():
            rows = [r for r in self.indexes["sites-conditional.csv"]
                    if r["constructor"] == name and r["module"].startswith("JSiteDerived")]
            self.assertEqual({r["function"]: r["assumptions"] for r in rows}, expected)
            for r in rows:
                body = Path(r["module"] + ".lean").read_text().splitlines()[int(r["lean_line"])]
                self.assertNotIn("local0", body + r["goal"])
        ops = calls.signatures(calls.table("totality.csv"))
        edges = calls.coercions(ops)
        shapes = calls.constructors(Path("JTyped.lean"))
        for rule, (_, clause, _) in zip(calls.table("rules.csv"), shapes, strict=True):
            if clause[0] not in cases:
                continue
            tree = sites.TermMap(ops, edges, calls.bind({}, clause[1]))
            guard = tree.start(*next(calls.schedule(rule, clause)))
            if guard.kind == "=":
                descriptor = guard.children[1]
                self.assertEqual(sites.sites_forward.typed_rule(descriptor)[0], "onlyValue")
                descriptor.children[2] = descriptor.children[0]
                self.assertIsNone(sites.sites_forward.typed_rule(descriptor))
            else:
                self.assertIsNotNone(sites.sites_forward.branch_outputs(guard))
                # A different default or an update to a different field
                # cannot be justified by the earlier disjunction.
                guard.text = guard.text.replace("undef_0", "null_0").replace(
                    "data_with_writable_2", "with_configurable_2")
                self.assertIsNone(sites.sites_forward.branch_outputs(guard))

    def test_previous_branch_joins(self):
        name = "red_spec_env_record_delete_binding_1_decl_indom"
        rows = [r for r in self.indexes["sites-local.csv"] + self.indexes["sites-conditional.csv"]
                if r["constructor"] == name and r["slot"] == "result"]
        self.assertEqual(Counter(r["assumptions"] for r in rows), {"g2": 4, "g1;g2;i1": 1})
        self.assertFalse(any(r["slot"] == "result" for r in self.indexes["sites-open.csv"]))
        p, x, y, u, v = (sites.Expr(t, []) for t in ("p", "x", "y", "u", "v"))
        a = sites.Expr("x = u", [x, u], kind="=")
        b = sites.Expr("y = v", [y, v], kind="=")
        clause = sites.Expr("choose p (x = u) (y = v)", [p, a, b], kind="choose")
        c = sites.Composition({}, sites.sites_rep.Projection({}), sites.sites_forward.Closure(), {"x": ".t_bool", "y": ".t_bool"})
        c.conversion = None
        c.accept(1, "guard", clause)
        self.assertEqual(c.equalities, [])
        # Even with both equalities on x, a clean result in only one of
        # the alternatives does not certify the common output.
        right = sites.Expr("x = v", [x, v], kind="=")
        clause = sites.Expr("choose p (x = u) (x = v)", [p, a, right], kind="choose")
        c.accept(2, "guard", clause)
        c.offer(u, sites.Fact("okU"))
        c.close()
        self.assertIsNone(c.evidence(x))
        c.offer(v, sites.Fact("okV"))
        c.close()
        self.assertEqual(c.evidence(x).dependencies, frozenset(["g2"]))

    def test_descriptor_returned_payload(self):
        for step, key in (("1c", "enumerable"), ("2c", "configurable"), ("4c", "writable")):
            rows = [r for r in self.indexes["sites-entry.csv"]
                    if r["constructor"] == f"red_spec_to_descriptor_{step}"]
            self.assertEqual([(r["premise"], r["path"], r["assumptions"]) for r in rows],
                             [("1", "2", "e3"), ("2", "2", "e3;g1;i3"),
                              ("2", "2.2", "e3;g1"), ("3", "3", "e3;g1;g2;i3")])
            self.assertEqual(rows[0]["function"], "convert_value_to_boolean_1")
            self.assertEqual(rows[1]["function"], f"descriptor_with_{key}_2")
        # No returned payload can be inferred from a throwing result, a
        # reference/empty result, a missing field or a different request.
        w = sites.Expr("v4", [])
        value = sites.Expr("value", [w], "resvalue_value_1")
        normal = sites.Expr("normal", [value], "res_normal_1")
        out = sites.Expr("out", [w, normal], "out_ter_2")
        request = sites.Expr("step", [out, w, w], "spec_to_descriptor_1c_3")
        read = sites.sites_forward.descriptor_payload
        self.assertIs(read(request)[2], w)
        for clause, other in ((request, "spec_to_descriptor_3c_3"), (out, "out_div_0"),
                              (normal, "res_throw_1"), (value, "resvalue_ref_1")):
            original = clause.fn
            clause.fn = other
            self.assertIsNone(read(request))
            clause.fn = original
            child = clause.children.pop()
            self.assertIsNone(read(request))
            clause.children.append(child)

    def test_descriptor_accessors(self):
        for step, field in (("5c", "get"), ("6c", "set")):
            name = f"red_spec_to_descriptor_{step}_ok"
            rows = [r for r in self.indexes["sites-conditional.csv"] if r["constructor"] == name]
            update, = [r for r in rows if r["function"] == f"descriptor_with_{field}_2"]
            self.assertEqual((update["premise"], update["assumptions"]), ("2", "g1;i3"))
            child, = [r for r in rows if r["role"] == "child" and r["path"] == "3"]
            self.assertEqual((child["premise"], child["assumptions"]), ("3", "g1;g2;i3"))
        # Neither the opposite error branch nor a check on a distinct value
        # allows this accessor to be decoded.
        c = sites.Composition({}, None, None, {"v1": "t_state", "v4": "t_value"})
        c.hypothesis("g1", "(((F.is_callable_2 v1 v4) = (F.false_0)) ∧ (v4 ≠ (F.undef_0)))")
        c.hypothesis("g2", "(¬ (((F.is_callable_2 v1 v4) = (F.false_0)) ∧ (v5 ≠ (F.undef_0))))")
        self.assertEqual(list(c.accessor(sites.Expr("v4", []))), [])

    def test_abort_guards(self):
        rules = {f"red_{k}_abort" for k in ("spec", "prog", "expr", "stat")}
        local = [r for r in self.indexes["sites-local.csv"] if r["constructor"] in rules]
        observed = [r for r in self.indexes["sites-entry.csv"] if r["constructor"] in rules]
        after = [r for r in self.indexes["sites-open.csv"] if r["constructor"] in rules]
        self.assertEqual({r["constructor"] for r in observed}, rules)
        self.assertTrue(all(r["assumptions"] == "e3" and r["symbol"].startswith("out_of_ext_")
                            and r["premise"] == "1" for r in observed))
        heads = [r for r in local if r["symbol"] == "abort"]
        self.assertEqual({r["constructor"] for r in heads}, rules)
        self.assertTrue(all(r["assumptions"] == "g1" and r["premise"] == "2" for r in heads))
        raw, = [r for r in local if r["symbol"] == "@specret_out"]
        header = Path(raw["module"] + ".lean").read_text().splitlines()[int(raw["lean_line"]) - 1]
        self.assertIn('(token : {t : T // sortOK "Type" t = true})', header)
        self.assertEqual(raw["assumptions"], "g1")
        # Matching is evidence after equality. It would be circular to
        # justify the Some pattern before the very same equality.
        self.assertEqual(Counter(r["symbol"] for r in after), {"Some": 4})

    def test_fault_is_not_a_successful_binding(self):
        # A recovered function location suffices for both continuation
        # descriptors. The original premises also accept normal true.
        for side in ("get", "set"):
            ctor = "red_expr_object_3_" + side
            critical = {(r["premise"], r["function"]) for r in self.indexes["sites-open.csv"]
                        if r["constructor"] == ctor}
            self.assertIn(("1", "descriptor_intro_6"), critical)
            self.assertIn(("2", "expr_object_4_4"), critical)

    def test_guarded_scope_and_order(self):
        source = Path("JExecution.lean").read_text()
        items = self.indexes["sites-repairs.csv"]
        self.assertTrue(all(r["scope"] == "JExecution" for r in items))
        self.assertEqual(Counter((r["status"], r["assumptions"]) for r in items),
                         {("proved", "extra1"): 2, ("conditional", "i3;extra1;g1"): 2,
                          ("conditional", "i1;i2;i3;d2"): 2,
                          ("conditional", "g1;extra1;table"): 1,
                          ("conditional", "i3;g1;extra1;table"): 2})
        self.assertEqual(Counter(r["basis"] for r in items),
                         {"Guard": 2, "Input": 2, "Child": 2, "Parser": 3})
        # The reference sites remain open. Only the checked execution
        # guards, and where necessary a separate parser contract, apply.
        pending = [r for r in self.indexes["sites-open.csv"] if r["role"] == "child"]
        closed = [r for r in items if r["role"] == "child"]
        self.assertEqual(Counter(map(sites.key, pending)), Counter(map(sites.key, closed)))
        lines = Path("JSiteRepair.lean").read_text().splitlines()
        for r in items:
            header = lines[int(r["lean_line"]) - 1]
            assumptions = re.findall(r"\((i\d+|extra\d+|g\d+|d\d+|table) : ", header)
            self.assertEqual(assumptions, r["assumptions"].split(";"))
            self.assertEqual("table : ParserOK cfg" in header, r["basis"] == "Parser")
            self.assertEqual("d2 : Previous cfg" in header, r["basis"] == "Child")
        marker = "      (∃ i, v6.val = Concrete.loc i) →"
        lines = source.splitlines()
        slot = lines.index(marker)
        lines[slot], lines[slot + 1] = lines[slot + 1], lines[slot]
        with self.assertRaisesRegex(ValueError, "location check must precede"):
            sites_repair.build(self.indexes["sites-open.csv"], sites.NS, "\n".join(lines))

    def test_repaired_child_provenance(self):
        source = Path("JExecution.lean").read_text()
        previous = "(.expr v0 v2 (F.spec_to_string_1 (F.lit2)) v6)"
        flag = "      (validEvalFlag v5 v4 v1) →\n"
        for marker, replacement, error in (
                (previous, previous.replace("v6", "v5"), "changed state flow"),
                (flag, "", "checked mode must precede")):
            self.assertEqual(source.count(marker), 1)
            with self.assertRaisesRegex(ValueError, error):
                sites_repair.build(self.indexes["sites-open.csv"], sites.NS, source.replace(marker, replacement))

    def test_dispatch_heads(self):
        labels, proofs, _ = sites_dispatch.cases()
        for mode in ("execution", "reference"):
            self.assertEqual(sum(len(proofs[mode, i]) for i in range(40)), 938)
        for key in ("expr_object_3_get", "expr_object_3_set"):
            self.assertEqual([i for i in labels if key in labels[i]], [6])
        self.assertIn("javascript", labels[0])
        self.assertEqual([i for i in labels if "expr_lazy_op_1" in labels[i]], [10])
        self.assertEqual([i for i in labels if "spec_to_boolean" in labels[i]], [11])

    def test_dispatch_forwards_the_actual_output(self):
        units, names = sites_dispatch.build()
        for mode in ("reference", "execution"):
            for suffix in ("_matching_cases", "_matching", "_filtered", "_filtered_exact", "_intercepted_cases"):
                self.assertIn(sites_dispatch.NAMESPACE + "." + mode + suffix, names)
        for kind in ("expr", "prog", "stat", "spec"):
            slot = "v4" if kind == "spec" else "v3"
            capture = f"(OutSelection.{kind} v2 {slot} same).2.2"
            branches = [line for filename, src in units.items() if filename.startswith("JSiteHeads")
                        for line in src.splitlines() if line.startswith(f"  | red_{kind}_abort ")]
            self.assertEqual(len(branches), 2)
            for line in branches:
                self.assertEqual(line.count(capture), 2)
                if kind == "spec":
                    self.assertIn("pass,⟨v4," + capture + ",rfl⟩", line)

    def test_whole_tree_audit(self):
        names = Path(sites_dispatch.AUDIT + ".lean").read_text().splitlines()
        for lemma in ("reference_split", "execution_split", "outside", "admissible", "healthy",
                      "notInput", "alwaysBlocked", "firstStep", "gap"):
            self.assertIn("#print axioms JsProof.JSCert.Typed.Inspection." + lemma, names)

    def test_checked_introductions(self):
        def blocks(text):
            lines = text.splitlines()
            starts = [i for i, line in enumerate(lines) if line.startswith("theorem red_")]
            self.assertEqual(len(starts), 938)
            return [lines[i:i+4] for i in starts]

        ordinary = blocks(Path("JOpenIntro.lean").read_text())
        strict = blocks(Path("JSiteOpenIntro.lean").read_text())
        for before, after in zip(ordinary, strict, strict=True):
            header, inputs, result, proof = after
            self.assertEqual(header, before[0])
            self.assertEqual(result.replace("Inspection.Open", "Open"), before[2])
            goal = result.strip().removeprefix("Inspection.Open cfg need ").removesuffix(" :=")
            ready = f"(definedHere : defined {goal} = true)"
            self.assertEqual(inputs.count(ready), 1)
            self.assertNotIn("(d0 : ", inputs.split(ready, 1)[0])
            self.assertNotRegex(inputs.split(ready, 1)[1], r"[(]h[0-9]+ : ")
            restored = inputs.replace("Inspection.Open", "Open").replace(ready, "")
            self.assertEqual(restored.split(), before[1].split())
            self.assertEqual(proof.count("definedHere"), 1)
            self.assertEqual(proof.replace("Execution.", "").replace("definedHere ", ""), before[3])

    def test_changed_ordinary_step_is_rejected(self):
        source = Path("JExecution.lean").read_text()
        opened = Path("JOpenIntro.lean").read_text()
        wrong = opened.replace(" d0 d1\n", " d1 d0\n", 1)
        self.assertNotEqual(opened, wrong)
        with self.assertRaisesRegex(ValueError, "not aligned"):
            sites_composition.introductions(source, wrong)

    def test_self_and_implicit_identity(self):
        # An erased coercion must not turn an assumption into a new theorem.
        t = sites.Expr("v2", [])
        u = sites.Expr("(show E .t_ext_expr from v2)", [t], kind="show")
        s = sites.Solver({})
        s.start(sites.Expr("judgment", [u, sites.Expr("v3", [])]))
        self.assertIsNone(s.evidence(t))
        self.assertIsNone(s.evidence(u))

    def test_future_child_and_guards(self):
        s = sites.Solver({})
        expr = sites.Expr("v1", [])
        site = dict.fromkeys(calls.KEY, "")
        site.update(premise="2", role="guard", slot="condition", proof="", goal="Safe v1")
        terms = sites.TermMap({}, {}, {})
        terms.terms[sites.key(site)[1:]] = expr
        for dep in ("d2", "d3", "g2", "g3"):
            s.known.clear()
            s.offer(expr, s.hypothesis(dep, "True"))
            with self.assertRaisesRegex(ValueError, "future premise"):
                sites.obligation(site, terms, s, [])

    def test_tampered_assumption(self):
        rows = self.indexes["sites-conditional.csv"]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory, "sites-conditional.csv")
            calls.save(path, [{**rows[0], "assumptions": ""}, *rows[1:]])
            with self.assertRaises(ValueError):
                calls.compare(path, rows)


if __name__ == "__main__":
    unittest.main()
