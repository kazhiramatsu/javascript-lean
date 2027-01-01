"""Discharge sites only on the guarded execution rules.

A guard added by a repair is never attributed to the pinned Coq source.
Its relative order, including the order before the descriptor binding,
is checked here. The execution ledger is generated later during replay,
so rescan JExecution directly rather than consult a potentially stale CSV.
"""

from pathlib import Path
import re

import calls


MODULE = "JSiteRepair"
AUDIT = MODULE + "Audit"


def key(r):
    return tuple(r[col] for col in calls.KEY)


def clauses(revised, remaining):
    rules = {r["constructor"]: r for r in calls.table("rules.csv")}
    baseline = {obs[0]: obs for _, obs, _ in calls.constructors(Path("JTyped.lean"))}
    active = {obs[0]: obs for _, obs, _ in calls.constructors(revised)}
    rows = {key(r): r for r in calls.scan(revised)}
    def check(name):
        original = baseline[name]
        current = active[name]
        plan = list(calls.schedule(rules[name], current, original[2]))
        sites = {(r["premise"], r["function"]): rows[key(r)] for r in remaining
                 if r["constructor"] == name and key(r) in rows and rows[key(r)]["goal"] == r["goal"]}
        return original, current, plan, sites

    return check


def accessors(check):
    for side in ("get", "set"):
        name = "red_expr_object_3_" + side
        original, obs, plan, sites = check(name)
        calls.require([(number, kind) for number, kind, _ in plan] ==
                      [("extra1", "guard"), (1, "guard"), (2, "child"), (0, "conclusion")],
                      name + ": location check must precede descriptor binding")
        location = calls.show(plan[0][2])
        calls.require(location == "(∃ i, v6.val = Concrete.loc i)" and
                      [name, obs[1], obs[2][1:], *obs[3:]] == original,
                      name + ": not the expected accessor repair")
        desc = sites["1", "descriptor_intro_6"]
        child = sites["2", "expr_object_4_4"]
        head = sites["0", "expr_object_3_" + side + "_4"]
        calls.require([(r["path"], r["role"], r["slot"]) for r in (desc, child, head)] ==
                      [("2", "guard", "condition"), ("3", "child", "input"), ("3", "conclusion", "input")],
                      name + ": changed occurrence")
        yield side, obs[1], location, calls.show(plan[1][2]), desc, child, head


def join_cases(check):
    for branch, argument, equality in (("undef", "(F.lit2)", "="), ("other", "v7", "≠")):
        name = "red_spec_call_array_proto_join_3_" + branch
        original, obs, plan, sites = check(name)
        # Unlike the reference rule, both steps must start at v0. Do not
        # use the current request as evidence for an unrelated state v1.
        expected = [(1, "guard", f"(v7 {equality} (F.undef_0))"),
                    (2, "child", f"(.expr v0 v2 (F.spec_to_string_1 {argument}) v6)"),
                    (3, "child", "(.expr v0 v2 (F.spec_call_array_proto_join_4_3 v3 v4 v6) v5)"),
                    (0, "conclusion", "(.expr v0 v2 (F.spec_call_array_proto_join_3_3 v3 v4 v7) v5)")]
        calls.require([(n, kind, calls.show(x)) for n, kind, x in plan] == expected and
                      obs[1] == [b for b in original[1] if b[0] != "v1"], name + ": changed state flow")
        yield branch, obs[1], expected[1][2], sites["0", "spec_call_array_proto_join_3_3"], \
            sites["3", "spec_call_array_proto_join_4_3"]


def eval_case(check):
    name = "red_spec_call_global_eval_1_string_parse"
    original, obs, plan, sites = check(name)
    calls.require([(n, kind) for n, kind, _ in plan] ==
                  [(1, "guard"), ("extra1", "guard"), (2, "child"), (0, "conclusion")] and
                  [name, obs[1], obs[2][:1], *obs[3:]] == original and
                  calls.show(plan[0][2]) == "(parses cfg v0 v1 v2)" and
                  calls.show(plan[1][2]) == "(validEvalFlag v5 v4 v1)",
                  name + ": checked mode must precede the eval continuation")
    return obs[1], sites


def build(remaining, ns, revised=Path("JExecution.lean")):
    lines = ["import JSiteFaultBoundary", "import JSiteParser", "", f"namespace {ns}", "open Concrete",
             "set_option maxRecDepth 18000", "set_option maxHeartbeats 3000000", ""]
    names, ledger = [], []

    def emit(row, ident, basis, deps, binders, proof):
        names.append(ns + "." + ident)
        item = {field: row[field] for field in (*calls.KEY, "slot", "function", "symbol", "domain", "goal")}
        item.update(scope="JExecution", basis=basis, assumptions=deps, module=MODULE,
                    lean_line=str(len(lines) + 1), proof=names[-1],
                    status="proved" if basis == "Guard" else "conditional")
        ledger.append(item)
        lines.extend([f"theorem {ident}{binders} : {row['goal']} := by", *proof, ""])

    checked = clauses(revised, remaining)
    for side, env, location, equality, desc, child, head in accessors(checked):
        def bind(*positions):
            return "".join(" " + calls.show(env[i]) for i in positions)

        check = " (extra1 : " + location + ")"
        which = "true" if side == "get" else "false"
        intro = f"repair_{side}_descriptor"
        emit(desc, intro, "Guard", "extra1", bind(6) + check,
             ["  obtain ⟨i,h⟩ := extra1", f"  exact FaultCollision.genuine h {which}"])
        ok = " (i3 : " + head["goal"].removeprefix("Safe ") + ".val.ok = true)"
        emit(child, f"repair_{side}_child", "Input", "i3;extra1;g1",
             bind(0, 3, 4, 5, 6, 7) + ok + check + " (g1 : " + equality + ")",
             [f'  have parts := inputs "expr_object_3_{side}" [v4.val,v5.val,(F.out_ter_2 v0 v6).val,v7.val] i3',
              f"  have desc := transfer g1 ({intro} v6 extra1).2",
              "  exact total_expr_object_4_4 v4 v5 v3 v7 (first parts) (first (rest parts)) desc",
              "    (first (rest (rest (rest parts))))"])
    for branch, env, previous, head, child in join_cases(checked):
        binders = "".join(" " + calls.show(b) for b in env if b[0] != "v5")
        binders += (" (i1 : v0.val.ok = true) (i2 : v2.val.ok = true)"
                    " (i3 : " + head["goal"].removeprefix("Safe ") + ".val.ok = true)"
                    " (d2 : Previous cfg " + previous + ")")
        sep = "(first (rest (rest fields)))"
        if branch == "undef":
            sep = "(total_value_prim_1 _ (total_prim_string_1 _ total_lit2.2).2).2"
        emit(child, "repair_join_" + branch, "Child", "i1;i2;i3;d2",
             " (cfg : Input)" + binders,
             ['  have fields := inputs "spec_call_array_proto_join_3" [v3.val,v4.val,v7.val] i3',
              f"  have arg := (total_spec_to_string_1 _ {sep}).2",
              "  have out : v6.val.ok = true := previousAnswer d2 ⟨i1,i2,arg⟩",
              "  exact total_spec_call_array_proto_join_4_3 _ _ _ (first fields) (first (rest fields)) out"])

    env, sites = eval_case(checked)
    binders = " (cfg : Input)" + "".join(" " + calls.show(b) for b in env if b[0] not in ("v3", "v6"))
    i3 = " (i3 : " + sites["0", "spec_call_global_eval_1_2"]["goal"].removeprefix("Safe ") + ".val.ok = true)"
    guards = " (g1 : parses cfg v0 v1 v2) (extra1 : Execution.validEvalFlag v5 v4 v1) (table : ParserOK cfg)"
    program = "  have programOk := parsedClean table g1 extra1"
    emit(sites["2", "funcbody_intro_2"], "repair_eval_body", "Parser", "i3;g1;extra1;table",
         binders + i3 + guards,
         [program, "  exact total_funcbody_intro_2 _ _ programOk (evalOperands i3).2"])
    emit(sites["2", "spec_call_global_eval_2_1"], "repair_eval_next", "Parser", "g1;extra1;table",
         binders + guards, [program, "  exact total_spec_call_global_eval_2_1 _ programOk"])
    emit(sites["2", "spec_entering_eval_code_3"], "repair_eval_enter", "Parser", "i3;g1;extra1;table",
         binders + i3 + guards,
         ["  have body := repair_eval_body cfg v0 v1 v2 v4 v5 i3 g1 extra1 table",
          "  have next := repair_eval_next cfg v0 v1 v2 v4 v5 g1 extra1 table",
          "  exact total_spec_entering_eval_code_3 _ _ _ (evalOperands i3).1 body.2 next.2"])
    names.extend(ns + "." + n for n in re.findall(
        r"^theorem ([\w.]+)\b", Path("JSiteParser.lean").read_text(), re.M))
    calls.require(len(names) == len(set(names)), "duplicate repair theorem")
    lines.extend([f"end {ns}", ""])
    return {MODULE + ".lean": "\n".join(lines),
            AUDIT + ".lean": f"import {MODULE}\n" + "".join("#print axioms " + n + "\n" for n in names)}, ledger, names
