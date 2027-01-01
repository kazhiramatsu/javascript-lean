"""Proofs of existence and uniqueness at the 34 argument extraction sites.

The original rule quantifies over candidate bindings before testing them.
We can derive a successful instantiation. This is distinct from requiring
every candidate, including an ill-formed one, to evaluate without a fault.
"""
import re
from collections import defaultdict
from pathlib import Path

import calls


TESTS = {"arguments_from_2", "arguments_first_and_rest_2"}
UNITS = ("JSiteArguments", "JSiteBinding")
NS = "JsProof.JSCert.Typed.Arguments"
MODULE = "JSiteBindingCases"


def bindings(test):
    """Accept only fixed vectors of fresh variables, or a fresh head and tail."""
    actual, pattern = test.children
    calls.require(re.fullmatch(r"v\d+", actual.text), "non-variable argument list")
    names = []
    if test.fn == "arguments_first_and_rest_2":
        calls.require(pattern.fn == "sym42" and pattern.types == (".t_value", "(.seq .t_value)"),
                      "unexpected head and rest shape")
        names = [(x.text, typ) for x, typ in zip(pattern.children, pattern.types, strict=True)]
    else:
        while pattern.fn == "sym47" and pattern.types == (".t_value",):
            arg, pattern = pattern.children
            names.append((arg.text, ".t_value"))
        calls.require(pattern.fn == "nil_0" and pattern.types == (".t_value",) and 1 <= len(names) <= 3,
                      "unexpected argument request pattern")
    calls.require(all(re.fullmatch(r"v\d+", v) for v, _ in names), "non-binding argument position")
    calls.require(len({v for v, _ in names}) == len(names), "repeated binding")
    return actual, names


def statement(test, names, sites):
    variables = [v for v, _ in names]
    candidates = [f"alternative{i}" for i in range(len(variables))]
    rename = dict(zip(variables, candidates, strict=True))
    other = re.sub(r"\bv\d+\b", lambda m: rename.get(m[0], m[0]), test.text)
    quantified = " ".join(f"({v} : E {s})" for v, s in names)
    choices = " ".join(f"({rename[v]} : E {s})" for v, s in names)
    equalities = " ∧ ".join(f"{rename[v]} = {v}" for v in variables)
    obligations = [f"holds {test.text}", *(r["goal"] for r in sites), *("Safe " + v for v in variables),
                   f"(∀ {choices}, holds {other} → {equalities})"]
    return f"∃ {quantified}, " + " ∧ ".join(obligations)


def vector(n, x):
    steps = [f"  have found := selected {n} {x} ok"]
    values, safe, cells = [], [], []
    xs, h, cursor = x, "ok", "found.2.2"
    for i in range(n):
        values.append(f"front {xs} {h}")
        cells.append(cursor + ".1")
        safe.append(cursor + ".2.1")
        cursor += ".2.2"
        if i < n - 1:
            steps += [f"  let t{i} := remaining {xs} {h}", f"  have h{i} := tailSafe {xs} {h}"]
            xs, h = f"t{i}", f"h{i}"
    parts = [*values, "found.1", "found.2.1", *cells, cursor, *safe, "?_"]
    matches = [f"b{i}" for i in range(n)]
    steps += ["  refine ⟨" + ", ".join(parts) + "⟩",
              f"  intro {' '.join(matches)} accepted",
              f"  have eq := (vector_iff {x} ok [{','.join(matches)}]).mp accepted"]
    exact, cur = [], "eq"
    for i in range(n):
        part = f"(List.cons.inj {cur})"
        exact.append(part + ".1")
        cur = part + ".2"
    steps.append("  exact " + (exact[0] if n == 1 else "⟨" + ", ".join(exact) + "⟩"))
    return steps


def partition(x):
    return [f"  have a := frontSafe {x} ok",
            f"  have b := tailSafe {x} ok",
            f"  have found := (pair_iff {x} ok (front {x} ok) (remaining {x} ok)).mpr ⟨rfl,rfl⟩",
            f"  exact ⟨front {x} ok, remaining {x} ok, found, safe _ (Site.positive found),",
            f"    total_sym42 _ _ a.2 b.2, a, b, fun y t => (pair_iff {x} ok y t).mp⟩"]


def build(rows, ops, edges, totals, term_map, solver_type, variable_names):
    sites = defaultdict(list)
    for row in rows:
        if row["role"] == "guard":
            sites[row["constructor"], row["premise"]].append(row)
    lines = ["import JSiteBinding", "", "namespace " + NS, "open Concrete Total Total.Site",
             "set_option maxRecDepth 16000", "set_option maxHeartbeats 4000000", ""]
    proofs = [NS + "." + n for unit in UNITS for n in re.findall(
        r"^theorem ([\w.]+)\b", Path(unit + ".lean").read_text(), re.M)]
    index = []
    seen = set()
    for rule, (_, exprs, _) in zip(calls.table("rules.csv"), calls.constructors(Path("JTyped.lean")), strict=True):
        name, binders, _, _, _ = exprs
        schedule = list(calls.schedule(rule, exprs))
        for pos, (i, role, guard) in enumerate(schedule[:-1]):
            matches = sites.get((name, str(i)), [])
            if not any(r["function"] in TESTS for r in matches):
                continue
            terms = term_map(ops, edges, calls.bind({}, binders))
            solver = solver_type(totals)
            goal = terms.start(*schedule[-1])
            solver.start(goal)
            condition = terms.start(i, role, guard)
            calls.require(condition.kind == "holds" and condition.children[0].fn in TESTS,
                          f"{name}: nonpositive argument test")
            test, = condition.children
            actual, names = bindings(test)
            x = actual.text
            order = sorted(matches, key=lambda r: len(r["path"].split(".")))
            calls.require(len(order) == len({r["path"] for r in order}), "ambiguous binding tree")
            expected = ([test.fn, "sym42"] if test.fn == "arguments_first_and_rest_2" else
                        [test.fn, *(["sym47"] * len(names)), "nil_0"])
            calls.require([r["function"] for r in order] == expected, f"{name}: unexpected binding sites")
            for item in order:
                term = terms.terms[tuple(item[k] for k in calls.KEY[1:])]
                calls.require("Safe " + term.text == item["goal"], f"{name}: occurrence mismatch")
            prior = " ".join([*(e.text for e in goal.children[:-1]),
                              *(calls.show(part) for _, _, part in schedule[:pos])])
            calls.require(not (variable_names(prior) & {v for v, _ in names}),
                          f"{name}: binding already constrained")
            fact = solver.known[x]
            calls.require(fact.dependencies == frozenset(["i3"]), f"{name}: no list input")
            premise = solver.conditions["i3"]
            variables = variable_names(premise + " " + fact.proof)
            head = " ".join(calls.show(b) for b in binders if b[0] in variables)
            claim = statement(test, names, order)
            theorem = "binding_" + name
            proofs.append(NS + "." + theorem)
            line = len(lines) + 1
            lines += [f"theorem {theorem} {head} (i3 : {premise}) :", f"    {claim} := by",
                      f"  have ok : Safe {x} := safe _ {fact.proof}"]
            lines += partition(x) if test.fn == "arguments_first_and_rest_2" else vector(len(names), x)
            lines.append("")
            for item in order:
                record = {k: item[k] for k in (*calls.KEY, "slot", "function", "goal")}
                record.update(source=x, bindings=";".join(v for v, _ in names), assumptions="i3",
                              module=MODULE, lean_line=str(line), proof=NS + "." + theorem,
                              status="constructed")
                index.append(record)
            seen.add((name, str(i)))
    calls.require(len(seen) == sum(r["function"] in TESTS for r in rows), "missing binding")
    calls.require(len(proofs) == len(set(proofs)), "nonunique binding proof")
    lines.append("end " + NS)
    return "\n".join(lines) + "\n", index, proofs
