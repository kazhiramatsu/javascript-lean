"""After-test facts and clean domains for the pinned helper guards.

An accepted positive Boolean certifies its complete argument tree. That
does not show that evaluating an arbitrary candidate would succeed. For
negative tests, prove both directions of an equivalent safe test instead.
Neither result contributes an unconditional entry to the safety ledger.
"""
from collections import defaultdict
import re
from pathlib import Path

import calls


ROOT = "JsProof.JSCert.Typed."
POSITIVE = "JSiteAccepted"
NEGATIVE = "JSiteNegativeCases"
UNITS = ("JSiteNegative", "JSiteGate")
CALL = "red_expr_call_3"
BRANDS = {
    "red_spec_call_bool_proto_to_string_not_bool": ("bool", "lit8", "prealloc_bool_proto_to_string_0"),
    "red_spec_call_bool_proto_value_of_not_bool": ("bool", "lit8", "prealloc_bool_proto_value_of_0"),
    "red_spec_call_number_proto_value_of_not_number": ("number", "lit11", "prealloc_number_proto_value_of_0"),
}
# red_spec_function_apply_3 has a total typed object-location witness.
REPLACED = {"red_spec_call_array_new_single_not_prim_number"}


def start(namespace, entry):
    return ["import " + entry, "", "namespace " + ROOT + namespace, "open Concrete Total Total.Site",
            "set_option maxRecDepth 18000", "set_option maxHeartbeats 5000000", ""]


def head(binders, needed):
    names = " ".join(calls.show(b) for b in binders if b[0] in needed)
    calls.require(needed <= {b[0] for b in binders}, f"unknown binder among {needed}")
    return names


def claims(matches, terms):
    proofs = []
    for item in matches:
        term = terms.terms[tuple(item[k] for k in calls.KEY[1:])]
        calls.require("Safe " + term.text == item["goal"], "guard occurrence mismatch")
        proofs.append(term)
    return proofs


def record(item, module, line, theorem, condition, status):
    row = {k: item[k] for k in (*calls.KEY, "slot", "function", "goal")}
    row.update(module=module, lean_line=str(line), proof=theorem, condition=condition, status=status)
    return row


def accepted(solver, guard, free):
    """Only use inversion of the *accepted* expression. No totality, other
    rules or independent assumptions about the input or output are used."""
    calls.require(guard.kind == "holds", "expected positive guard")
    test, = guard.children
    calls.require(test.fn, f"not a helper test: {test.text}")
    solver.accept_guard(guard, solver.hypothesis("g", guard.text))

    def walk(term):
        calls.require(term.text in solver.known, f"no inverse rule for {term.text}")
        if term.fn or term.kind == "show":
            solver.descend(term, solver.known[term.text])
            for child in term.children:
                walk(child)
        else:
            calls.require(not term.children and term.text in free, f"not an argument: {term.text}")

    walk(test)
    calls.require(free <= set(solver.known), f"missing evidence: {free - set(solver.known)}")
    return solver.known


def emit_positive(lines, rows, proofs, name, i, binders, terms, guard, matches, solver, names):
    test, = guard.children
    free = names(test.text)
    args = [b[0] for b in binders if b[0] in free]
    known = accepted(solver, guard, free)
    targets = [expr.text for expr in claims(matches, terms)] + args
    goals = " ∧ ".join("Safe " + term for term in targets)
    steps = [f"safe {term} {known[term].proof}" for term in targets]
    calls.require(all(known[t].dependencies == {"g"} for t in targets), "extra guard premise")
    theorem = f"clean_{name}_{i}"
    qualified = ROOT + "Accepted." + theorem
    proofs.append(qualified)
    first = len(lines) + 1
    claim = f"holds {test.text}"
    lines += [f"theorem {theorem} {head(binders, free)} (g : {claim}) :",
              f"    {goals} :=", "  " + (steps[0] if len(steps) == 1 else "⟨" + ", ".join(steps) + "⟩"), ""]
    for item in matches:
        rows.append(record(item, POSITIVE, first, qualified, claim, "after_true"))


def negative_case(name, goal, guard, operands):
    s, c, action, _ = goal.children
    premise = f"Invariant.At {s.text}.val {c.text}.val .t_ext_expr {action.text}.val"
    if name == CALL:
        calls.require(action.fn == "expr_call_3_4" and guard.kind == "∨", "unexpected callable guard")
        r, value, b, reply = action.children
        calls.require(reply.fn == "ret_2", "missing earlier argument-list reply")
        t, xs = reply.children
        state, receiver = t.text, value.text
        locations = [z.fn for z in operands]
        calls.require(locations == ["type_of_1", "type_object_0", "value_object_1",
                                    "is_callable_2", "value_object_1"], "unrecognized call branch")
        right = (f"((Safe (F.type_of_1 {receiver}) ∧ Safe F.type_object_0 ∧ "
                 f"F.type_of_1 {receiver} ≠ F.type_object_0) ∨ "
                 f"(∃ local0 : E .t_object_loc, {receiver} = F.value_object_1 local0 ∧ "
                 f"Safe local0 ∧ Safe (F.value_object_1 local0) ∧ "
                 f"Safe (F.is_callable_2 {state} local0) ∧ (F.is_callable_2 {state} local0).val = no))")
        conclusion = f"(callSlot {state}.val {receiver}.val).ok = true ∧ ({guard.text} ↔ {right})"
        body = [f"  obtain ⟨heap,live,slot⟩ := callInputs {r.text} {receiver} {b.text} {state} {xs.text} entry",
                f"  exact ⟨slot,callGate {state} {receiver} (safe _ heap.clean) (safe _ live.clean)⟩"]
    else:
        kind, key, builtin = BRANDS[name]
        calls.require(action.fn == "spec_call_prealloc_3" and guard.kind == "∀", "unexpected view guard")
        op, v, args = action.children
        calls.require(op.fn == builtin and [x.fn for x in operands] ==
                      ["value_viewable_as_4", key, f"prim_{kind}_1"], "unrecognized brand branch")
        test, _, cast = operands
        right = (f"∀ local0 : E .t_{kind}, Safe local0 → Safe {cast.text} ∧ "
                 f"Safe {test.text} ∧ {test.text}.val = no")
        slots = (f'({v.text}.val.ty = "object" → (getObj {s.text}.val {v.text}.val).ok = true ∧ '
                 f'(slot (getObj {s.text}.val {v.text}.val) "object_class_").ok = true ∧ '
                 f'(slot (getObj {s.text}.val {v.text}.val) "object_prim_value_").ok = true)')
        conclusion = f"Safe {operands[1].text} ∧ {slots} ∧ ({guard.text} ↔ {right})"
        body = [f"  obtain ⟨live,reads⟩ := preallocInputs {op.text} {v.text} {args.text} entry",
                f"  exact ⟨total_{key},reads,{kind}View {s.text} {v.text} (safe _ entry.state.clean) (safe _ live.clean)⟩"]
    return premise, conclusion, body


def build(rows, ops, edges, totals, term_map, solver_type, names, remaining):
    sites = defaultdict(list)
    for row in rows:
        if row["role"] == "guard":
            sites[row["constructor"], row["premise"]].append(row)
    unresolved = {(r["constructor"], r["premise"]) for r in remaining if r["role"] == "guard"}
    pos = start("Accepted", "JSiteBase")
    neg = start("Negatives", UNITS[-1])
    post, domains = [], []
    positive_names = []
    negative_names = [ROOT + "Negatives." + name for unit in UNITS
                      for name in re.findall(r"^theorem ([\w.]+)\b", Path(unit + ".lean").read_text(), re.M)]
    covered = set()
    for rule, (_, exprs, _) in zip(calls.table("rules.csv"), calls.constructors(Path("JTyped.lean")), strict=True):
        name, binders, _, _, _ = exprs
        plan = list(calls.schedule(rule, exprs))
        terms = term_map(ops, edges, calls.bind({}, binders))
        for i, role, syntax in plan[:-1]:
            if role != "guard":
                continue
            items = sites[name, str(i)]
            if syntax[0] == "holds":
                guard = terms.start(i, role, syntax)
                calls.require(items and len(items) == sum(k[:2] == (str(i),role) for k in terms.terms),
                              "unmapped positive guard")
                emit_positive(pos, post, positive_names, name, i, binders, terms, guard, items,
                              solver_type(totals), names)
            # Keep the stronger exact-domain proof of the callable test
            # independently of its universally safe local occurrences.
            if (name, str(i)) not in unresolved and (name, str(i)) != (CALL, "1"):
                continue
            if not re.search("¬|≠", calls.show(syntax)):
                continue
            calls.require(str(i) == "1" and name in {CALL, *BRANDS, *REPLACED}, f"unexpected open negation {name}")
            covered.add(name)
            if name in REPLACED:
                continue
            guard = terms.start(i, role, syntax)
            goal = terms.start(*plan[-1])
            pre, claim, body = negative_case(name, goal, guard, claims(items, terms))
            binder = head(binders, names(pre))
            theorem = "domain_" + name
            qualified = ROOT + "Negatives." + theorem
            negative_names.append(qualified)
            first = len(neg) + 1
            neg += [f"theorem {theorem} {binder} (entry : {pre}) :", f"    {claim} := by", *body, ""]
            for item in items:
                domains.append(record(item, NEGATIVE, first, qualified, pre, "clean_domain_iff"))
    calls.require(covered == {CALL, *BRANDS, *REPLACED}, "unreviewed change to open negative guards")
    pos.append("end " + ROOT + "Accepted")
    neg.append("end " + ROOT + "Negatives")
    result = {POSITIVE + ".lean": "\n".join(pos) + "\n", NEGATIVE + ".lean": "\n".join(neg) + "\n"}
    ledgers = {"sites-accepted.csv": post, "sites-negative.csv": domains}
    audits = {}
    for module, declarations in ((POSITIVE, positive_names), (NEGATIVE, negative_names)):
        calls.require(len(declarations) == len(set(declarations)), f"duplicate {module} name")
        audits[module + "Audit"] = declarations
        result[module + "Audit.lean"] = f"import {module}\n" + "".join(
            "#print axioms " + n + "\n" for n in declarations)
    return result, ledgers, audits
