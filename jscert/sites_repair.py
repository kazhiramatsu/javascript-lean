"""Discharge sites only on the guarded execution rules.

A guard added by a repair is never attributed to the pinned Coq source.
Its relative order, including the order before the descriptor binding,
is checked here. The execution ledger is generated later during replay,
so rescan JExecution directly rather than consult a potentially stale CSV.
"""

from pathlib import Path

import calls


MODULE = "JSiteRepair"
AUDIT = MODULE + "Audit"


def key(r):
    return tuple(r[col] for col in calls.KEY)


def accessors(revised, remaining):
    rules = {r["constructor"]: r for r in calls.table("rules.csv")}
    baseline = {obs[0]: obs for _, obs, _ in calls.constructors(Path("JTyped.lean"))}
    active = {obs[0]: obs for _, obs, _ in calls.constructors(revised)}
    rows = {key(r): r for r in calls.scan(revised)}
    for side in ("get", "set"):
        name = "red_expr_object_3_" + side
        rule, obs, original = rules[name], active[name], baseline[name]
        plan = list(calls.schedule(rule, obs, original[2]))
        calls.require([(number, kind) for number, kind, _ in plan] ==
                      [("extra1", "guard"), (1, "guard"), (2, "child"), (0, "conclusion")],
                      name + ": location check must precede descriptor binding")
        location = calls.show(plan[0][2])
        calls.require(location == "(∃ i, v6.val = Concrete.loc i)" and
                      [name, obs[1], obs[2][1:], *obs[3:]] == original,
                      name + ": not the expected accessor repair")
        sites = {(r["premise"], r["function"]): rows[key(r)] for r in remaining
                 if r["constructor"] == name and key(r) in rows and rows[key(r)]["goal"] == r["goal"]}
        desc = sites["1", "descriptor_intro_6"]
        child = sites["2", "expr_object_4_4"]
        head = sites["0", "expr_object_3_" + side + "_4"]
        calls.require([(r["path"], r["role"], r["slot"]) for r in (desc, child, head)] ==
                      [("2", "guard", "condition"), ("3", "child", "input"), ("3", "conclusion", "input")],
                      name + ": changed occurrence")
        yield side, obs[1], location, calls.show(plan[1][2]), desc, child, head


def build(remaining, ns, revised=Path("JExecution.lean")):
    lines = ["import JSiteFaultBoundary", "", f"namespace {ns}", "open Concrete",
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

    for side, env, location, equality, desc, child, head in accessors(revised, remaining):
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
    lines.extend([f"end {ns}", ""])
    return {MODULE + ".lean": "\n".join(lines),
            AUDIT + ".lean": f"import {MODULE}\n" + "".join("#print axioms " + n + "\n" for n in names)}, ledger, names
