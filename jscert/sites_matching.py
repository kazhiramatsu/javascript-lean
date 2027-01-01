"""A posteriori safety of individual successful alternatives.

Add checks at the guard occurrence's own branch. The claim is an iff
under earlier evidence. No forward proof may depend on these results.
The old numeric inequality is a counterexample, recorded separately.
"""
from collections import defaultdict
from dataclasses import replace
from pathlib import Path
import re

import calls
import sites_forward
import sites_rep
from sites_rejected import by_site

BASE = "JSiteMatching"
MODULE = BASE + "Cases"
AUDIT = BASE + "Audit"
ROOT = "JsProof.JSCert.Typed.Matching"
TABLE = "sites-matching.csv"
COUNTER = "sites-old-test.csv"
NUMBER = "red_spec_call_array_new_single_not_prim_number"


def renamed(x):
    """Use fresh internal proof names for *this* branch only."""
    return replace(x, text=re.sub(r"\blocal(\d+)\b", r"matchVar\1", x.text),
                   children=[renamed(c) for c in x.children])


def under(item, path):
    position = tuple(map(int, item["path"].split(".")))
    return position[:len(path)] == path


def grouped(items):
    out = defaultdict(list)
    for k, row in items.items():
        out[k[:2]].append(row)
    return out


def base_fields(item):
    return {k: v for k, v in item.items() if k not in
            ("binding", "candidate", "type", "module", "lean_line", "proof", "status")}


class Proof:
    def __init__(self, ops, edges, term_map, composition, projection, closure, totals, rule, clause):
        name, binders, _, _, _ = clause
        self.name = name
        self.binders = binders
        self.solver = lambda env: composition(totals, projection, closure, env)
        self.terms = term_map(ops, edges, calls.bind({}, binders))
        self.plan = list(calls.schedule(rule, clause))
        self.goal = self.terms.start(*self.plan[-1])
        self.premises = {i: (role, self.terms.start(i, role, node), node)
                         for i, role, node in self.plan[:-1]}

    def proof(self, index, items, names):
        role, guard, syntax = self.premises[index]
        calls.require(role == "guard", "expected guard")
        self.paths, self.conditions = {}, {}
        self.index = index
        lhs = guard.text
        rhs, term = self.walk(guard, syntax, items, (), ())
        statement = lhs + " ↔ " + rhs
        deps = sorted(self.conditions)
        assumptions = "".join(f" ({k} : {self.conditions[k]})" for k in deps)
        used = names(assumptions + " " + term + " " + statement)
        formals = "".join(" " + calls.show(b) for b in self.binders if b[0] in used and b[0] != "α")
        if "α" in used or "α" in formals:
            formals = " (α : Ty)" + formals
        if "cfg" in used:
            formals = " (cfg : Input)" + formals
        calls.require(len(items) == len(self.paths), "missing branch of a matched guard")
        return formals + assumptions + " : " + statement, term, ";".join(deps)

    def walk(self, node, syntax, items, path, scope):
        if not items:
            return node.text, "Iff.rfl"
        if node.kind == "∨":
            calls.require(len(syntax) == 3 and syntax[1] == "∨", "non-binary alternatives")
            pieces = []
            for j, x in enumerate(node.children, 1):
                entered = path + (j,)
                branch = [item for item in items if under(item, entered)]
                pieces.append(self.walk(x, syntax[2*(j-1)], branch, entered, scope))
            (p, a), (q, b) = pieces
            return f"({p} ∨ {q})", f"(Matching.cases {a} {b})"
        if node.kind == "∃":
            binders = syntax[1:-2]
            calls.require(binders and syntax[-2] == "," and len(node.children) == 1, "missing binder")
            shape = " ".join(calls.show(b) for b in binders)
            body, proof = self.walk(node.children[0], syntax[-1], items, path + (1,), (*scope, *binders))
            for b in reversed(binders):
                name = b[0].replace("local", "matchVar")
                proof = f"(Matching.binds (fun {name} => {proof}))"
            return f"(∃ {shape}, {body})", proof
        calls.require(node.kind in {"=", "∧"}, f"unexpected selected branch {self.name} {node.kind}")
        solver = self.solver(self.terms.env)
        solver.start(self.goal)
        for step, (role, expr, _) in self.premises.items():
            if step == self.index:
                break
            solver.add(expr)
            solver.close()
            solver.accept(step, role, expr)
        test = renamed(node)
        solver.add(test)
        solver.close()
        solver.accept(self.index, "guard", test)
        solver.close()
        branch_goals = []
        evidence = []
        for item in items:
            k = tuple(item[key] for key in calls.KEY[1:])
            calls.require(scope == self.terms.scopes[k] and under(item, path), "misplaced quantified test")
            expr = self.terms.terms[k]
            calls.require("Safe " + expr.text == item["goal"], "changed branch term")
            self.paths[k] = ".".join(map(str, path)) or "root"
            branch_goals.append(item["goal"])
            evidence.append(self.recover(solver, renamed(expr)))
        bundle = " ∧ ".join(branch_goals)
        result = "⟨" + ", ".join(evidence) + "⟩" if len(evidence) > 1 else evidence[0]
        return f"({node.text} ∧ {bundle})", f"(Matching.attach (fun g{self.index} => {result}))"

    def recover(self, solver, expr):
        if m := re.fullmatch(r"red_(prog|stat|expr|spec)_abort", self.name):
            calls.require(expr.fn == "Some_1" and self.index == 1, "unexpected output extractor")
            x = expr.children[0].text
            return f"(@total_Some_1 .t_out {x} (OutSelection.{m[1]} v2 {x} g1).2.1)"
        fact = solver.evidence(expr)
        calls.require(fact and f"g{self.index}" in fact.dependencies,
                      f"{self.name}: cannot recover from match: {expr.text}")
        for key in fact.dependencies - {f"g{self.index}"}:
            calls.require(key[0] in ("i", "r", "e") or int(key[1:]) < self.index,
                          f"{self.name}: forward reference to {key}")
            self.conditions[key] = solver.conditions[key]
        return f"(safe {expr.text} {fact.proof})"


def mismatch(items, proof):
    # This separate counterexample is a success of the *guard*, unlike
    # the arbitrary candidates which the equality/positive guards reject.
    code = proof.premises[1][1]
    calls.require(code.text == "(v5 ≠ (F.value_prim_1 (F.prim_number_1 v6)))" and
                  [item["function"] for item in items] == ["value_prim_1", "prim_number_1"] and
                  all(item["candidate"] == "v6" and item["type"] == ".t_number" for item in items),
                  "changed array constructor test")
    fixed = [decl for _, decl, _ in calls.constructors(Path("JExecution.lean")) if decl[0] == NUMBER]
    calls.require(len(fixed) == 1, "missing revised array constructor")
    calls.require(calls.show(fixed[0][2][0]) == "(Guard.singleItem v5.val = true)",
                  "unexpected revised numeric test")
    rows = []
    lines = Path(BASE + ".lean").read_text().splitlines()
    line = next(i for i,x in enumerate(lines, 1) if x.startswith("theorem oldNumberTest "))
    for item in items:
        rows.append(dict(base_fields(item), condition=code.text, module=BASE, lean_line=str(line),
                         proof=ROOT + ".oldNumberTest", revised=ROOT + ".separated",
                         status="accepted_failure"))
    return rows


def build(indexes, ops, edges, term_map, composition, names):
    fields = {"attributes_accessor_of_attributes_data_1": "toAccessor",
              "attributes_data_of_attributes_accessor_1": "toData",
              "attributes_data_writable_1": "readWritable",
              "attributes_data_with_writable_2": "setWritable"}

    class Branch(composition):
        def forward(self, expr):
            super().forward(expr)
            facts = [self.known.get(x.text) for x in expr.children]
            if expr.fn in fields and all(facts):
                args = [x.text for x in expr.children] + [f.proof for f in facts]
                term = "(Matching." + fields[expr.fn] + " " + " ".join(args) + ").2"
                deps = frozenset().union(*(f.dependencies for f in facts))
                self.offer(expr, replace(facts[0], proof=term, dependencies=deps))

    todo = by_site(indexes["sites-rejected.csv"])
    positive = by_site(indexes["sites-accepted.csv"])
    negative = by_site(indexes["sites-negative.csv"])
    calls.require(not positive.keys() & negative.keys(), "ambiguous postcondition")
    items = grouped({k: r for k,r in todo.items() if k not in positive and k not in negative})
    needed = {k[0] for k in items}
    projection = sites_rep.Projection(ops)
    closure = sites_forward.Closure()
    totals = {r["function"]: r for r in calls.table("totality.csv")}
    claims, old = [], []
    lines = ["import JSiteMatching", "import JSiteBranch", "import JSiteReturned",
             "import JSiteFollow", "import JSiteWitness", "", "namespace " + ROOT,
             "open Concrete Total Total.Site", "set_option maxRecDepth 18000",
             "set_option maxHeartbeats 4500000", "set_option backward.match.sparseCases false",
             "set_option Elab.async false", ""]
    proofs = [ROOT + "." + n for n in re.findall(r"^theorem ([\w.]+)\b", Path(BASE + ".lean").read_text(), re.M)]
    for rule, (_, clause, _) in zip(calls.table("rules.csv"), calls.constructors(Path("JTyped.lean")), strict=True):
        name = clause[0]
        if name not in needed:
            continue
        proof = Proof(ops, edges, term_map, Branch, projection, closure, totals, rule, clause)
        for index in proof.premises:
            if (name, str(index)) not in items:
                continue
            targets = items[name, str(index)]
            if name == NUMBER:
                old.extend(mismatch(targets, proof))
                continue
            statement, term, deps = proof.proof(index, targets, names)
            label = f"match_{name}_{index}"
            proofs.append(ROOT + "." + label)
            for item in targets:
                key = tuple(item[k] for k in calls.KEY[1:])
                claims.append(dict(base_fields(item), alternative=proof.paths[key], assumptions=deps,
                                   module=MODULE, lean_line=str(len(lines)+1), proof=proofs[-1],
                                   status="matched_iff"))
            lines.extend([f"theorem {label}{statement} :=", "  " + term, ""])
    matched = set(by_site(claims)) | set(by_site(old))
    calls.require(len(matched) == len(claims) + len(old) and
                  matched == todo.keys() - positive.keys() - negative.keys(), "incomplete guard boundary")
    lines.extend(["end " + ROOT, ""])
    sources = {MODULE + ".lean": "\n".join(lines), AUDIT + ".lean": f"import {MODULE}\n" +
               "".join("#print axioms " + n + "\n" for n in proofs)}
    return sources, {TABLE: claims, COUNTER: old}, proofs
