"""Map the continuation extractor and its guard back to typed rule sites.

Only Invariant.At is used to show the extractor itself can run. The later
abort test follows from equality alone, because a failed read can never
equal a failed Some. The latter is a *pattern*, not a prior calculation.
"""
from collections import defaultdict
from pathlib import Path
import re

import calls

UNITS = ("JSitePositions", "JSiteSelection", "JSiteAbort")
MODULE = "JSiteAbortCases"
AUDIT = MODULE + "Audit"


def guards(kind, binders, plan, matches):
    title = f"red_{kind}_abort"
    payload = "v4" if kind == "spec" else "v3"
    read = f"out_of_ext_{kind}_1"
    target = "(.request α)" if kind == "spec" else ".t_ext_" + kind
    parsed = calls.bind({}, binders)
    channels = {"v0": ".t_state", "v1": ".t_execution_ctx", "v2": target, payload: ".t_out"}
    calls.require({n: calls.show(t) for n,t in parsed.items()} == channels,
                  f"{title}: changed input bindings")
    calls.require([role for _,role,_ in plan] == ["guard", "guard", "guard", "conclusion"],
                  f"{title}: changed order")
    claim = f"((F.{read} v2) = (F.Some_1 {payload}))"
    test = f"(holds (F.abort_1 {payload}))"
    not_caught = f"(¬ (holds (F.abort_intercepted_{kind}_1 v2)))"
    result = f"(abnormal α {payload})" if kind == "spec" else payload
    calls.require([calls.show(x) for _,_,x in plan] ==
                  [claim, test, not_caught, f"(.{kind} v0 v1 v2 {result})"], f"{title}: changed terms")
    index = {row["symbol"]: row for row in matches}
    expected = {"out_of_ext_" + kind, "Some", "abort", "abort_intercepted_" + kind}
    if kind == "spec":
        expected.add("@specret_out")
    calls.require(set(index) == expected and len(index) == len(matches), f"{title}: changed calls")
    calls.require(index["out_of_ext_" + kind]["path"] == "1" and index["Some"]["path"] == "2"
                  and index["abort"]["path"] == "1", f"{title}: changed occurrence")

    def args(*names):
        return "".join(" " + calls.show(b) for b in binders if b[0] in names or b[0] == "α")

    entry = f"Invariant.At v0.val v1.val {target} v2.val"
    input_ok = f" (e3 : {entry})"
    equality = f" (g1 : {claim})"
    ext = f"(OutSelection.{kind} v2 {payload} g1)"
    observed = f"{ext}.2.1"
    some = f"(@total_Some_1 .t_out {payload} {observed})"
    return (
        (index["out_of_ext_" + kind], "Entry", "select", ["e3"], args("v0","v1","v2") + input_ok,
         f"total_{read} v2 e3.cleanCode (OutSelection.entered rfl e3).positions"),
        (index["abort"], "Guard", "test", ["g1"], args("v2",payload) + equality,
         f"total_abort_1 {payload} {observed}"),
        *([(index["@specret_out"], "Guard", "erase", ["g1"], args("v2",payload) +
            ' (token : {t : T // sortOK "Type" t = true})' + equality,
            f"OutSelection.erased token {payload} {observed}")] if kind == "spec" else []),
        # A postcondition for a *matched* pattern is not a safety proof of
        # the Some call before the presentation of that pattern.
        (None, "After", "selected", [], args(*channels) + input_ok + equality,
         (f'{index["Some"]["goal"]} ∧ Invariant.Outcome {payload}.val ∧ '
          f'Invariant.Advances v0.val {payload}.val',
          f"⟨{some},OutSelection.extracted (OutSelection.entered rfl e3) {ext}.2.2⟩")))


def build(rows, selected, positions, ns):
    lines = [f"import {UNITS[-1]}", "", f"namespace {ns}", "open Concrete",
             "set_option maxRecDepth 18000", "set_option maxHeartbeats 5000000", ""]
    names = ["JsProof.JSCert.Typed.OutSelection." + name for unit in UNITS
             for name in re.findall(r"^theorem ([\w.]+)\b", Path(unit + ".lean").read_text(), re.M)]
    by_rule = defaultdict(list)
    for row in rows:
        by_rule[row["constructor"]].append(row)
    kinds = {"prog", "stat", "expr", "spec"}
    for rule, (_, exprs, _) in zip(calls.table("rules.csv"), calls.constructors(Path("JTyped.lean")), strict=True):
        name, binders, _, _, _ = exprs
        if name not in {f"red_{k}_abort" for k in kinds}:
            continue
        kind = name.split("_")[1]
        kinds.remove(kind)
        plan = list(calls.schedule(rule, exprs))
        for row, level, label, deps, args, body in guards(kind, binders, plan, by_rule[name]):
            ident = f"abort_{kind}_{label}"
            names.append(f"{ns}.{ident}")
            if row is None:
                goal, body = body
            else:
                key = tuple(row[col] for col in calls.KEY)
                calls.require(key not in selected and not row["proof"], f"duplicate site {key}")
                calls.require(all(dep == "e3" or row["role"] == "conclusion" or
                                  int(dep[1:]) < int(row["premise"]) for dep in deps),
                              f"future guard for {key}")
                selected[key] = level, ident, deps
                positions[ident] = MODULE, len(lines)+1
                goal = row["goal"]
            lines.extend([f"theorem {ident}{args} : {goal} :=", "  " + body, ""])
    calls.require(not kinds and len(names) == len(set(names)), "incomplete continuation checks")
    lines.extend([f"end {ns}", ""])
    return {MODULE + ".lean": "\n".join(lines),
            AUDIT + ".lean": f"import {MODULE}\n" + "".join("#print axioms " + n + "\n" for n in names)}, names
