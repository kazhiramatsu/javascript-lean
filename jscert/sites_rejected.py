"""Check the exact boundary of the remaining arbitrary-candidate goals.

For a free rule variable, disallow every variable in the conclusion inputs
and in all earlier premises, including earlier children. A quantified name
belongs only to its local guard. The generated theorem universally fixes
all other operands and constructs a typed counterexample for just one
candidate. It does not assert that the current guard accepts it, that a
short-circuit branch is taken, or that any program reaches that guard.
"""
from collections import defaultdict
import json
from pathlib import Path
import re

import calls

ROOT = "JsProof.JSCert.Typed.Rejected"
BASE = "JSiteRejected"
MODULE = BASE + "Cases"
AUDIT = BASE + "Audit"
TABLE = "sites-rejected.csv"

# Proof-bearing examples from Rejected, including a scope-chain list
# whose members would themselves have intrinsically safe types.
EXAMPLES = {
    ".t_attributes_accessor": "accessor",
    ".t_attributes_data": "data",
    ".t_attributes": "attrs",
    ".t_value": "value",
    ".t_bool": "flag",
    ".t_number": "number",
    ".t_prim": "primitive",
    ".t_string": "text",
    ".t_label": "label",
    ".t_expr": "expr",
    ".t_funcbody": "functionBody",
    ".t_resvalue": "resultValue",
    ".t_mutability": "mutability",
    ".t_object": "obj",
    ".t_builtin_get_own_prop": "read",
    ".t_state": "state",
    ".t_out": "outcome",
    ".t_env_record": "environment",
    ".t_decl_env_record": "declarative",
    "(.seq .t_env_loc)": "scopeChain",
}


def example(t):
    if proof := EXAMPLES.get(calls.show(t)):
        return proof
    if isinstance(t, list) and len(t) == 2 and (inner := example(t[1])):
        if t[0] == ".opt":
            return "(optional " + inner + ")"
        if t[0] == ".seq":
            return "(singleton " + inner + ")"


def propagation(expr, binder, symbols, root=False):
    if expr.text == binder:
        return "bad"
    if expr.kind == "choose":
        # The condition may itself contain this binder. Require failure
        # of both values, without assuming which branch is selected.
        p, x, y = expr.children
        a = propagation(x, binder, symbols)
        b = propagation(y, binder, symbols)
        if a and b:
            return f"(either {p.text} {x.text} {y.text} {a} {b})"
        return None
    if expr.kind == "show":
        return propagation(expr.children[0], binder, symbols)
    if expr.fn:
        for index, child in enumerate(expr.children):
            reason = propagation(child, binder, symbols)
            if reason:
                trail = "(head " + reason + ")"
                for _ in range(index):
                    trail = "(later " + trail + ")"
                fn = "failed" if root else "propagate"
                k = json.dumps(symbols[expr.fn], ensure_ascii=False)
                xs = "[" + ",".join(x.text + ".val" for x in expr.children) + "]"
                return f"({fn} {k} {xs} {trail})"


def candidates(variables, env, used, scope):
    calls.require(env.keys().isdisjoint(scope), "quantifier shadows a rule parameter")
    available = (env.keys() - used) | scope.keys()
    return sorted(variables & available, key=lambda x: (x not in scope, x))


def rejection(item, terms, used, binders, names, symbols):
    key = tuple(item[n] for n in calls.KEY[1:])
    expr, scope = terms.terms[key], terms.scopes[key]
    calls.require(item["goal"] == "Safe " + expr.text and expr.fn == item["function"],
                  "changed candidate expression")
    locals_ = calls.bind({}, scope)
    free = names(expr.text)
    calls.require(free <= (terms.env.keys() | locals_.keys()), "unknown candidate name")
    for name in candidates(free, terms.env, used, locals_):
        ty = (terms.env | locals_)[name]
        proof = example(ty)
        reason = propagation(expr, name, symbols, root=True)
        if not (proof and reason):
            continue
        formals = [b for b in (*binders, *scope) if b[0] in free and b[0] != name]
        args = "".join(" " + calls.show(b) for b in formals)
        tag = json.dumps(item["symbol"], ensure_ascii=False)
        conclusion = (f"∃ {name} : E {calls.show(ty)}, {name}.val.ok = false ∧ "
                      f"{expr.text}.val = .fault {tag} ∧ ¬ {item['goal']}")
        body = [f"  obtain ⟨{name},bad⟩ := {proof}",
                f"  exact ⟨{name},bad,rejected {expr.text} {tag} {reason}⟩"]
        return name, calls.show(ty), ("quantified" if name in locals_ else "fresh"), args, conclusion, body
    raise ValueError(f"missing independent typed failure: {item['constructor']} {key}")


def by_site(rows):
    index = {tuple(r[k] for k in calls.KEY): r for r in rows}
    calls.require(len(index) == len(rows), "duplicate boundary site")
    return index


def partition(indexes, rejected):
    pending = set(by_site(indexes["sites-open.csv"]))
    patterns = pending & set(by_site(indexes["sites-patterns.csv"]))
    repairs = set(by_site(indexes["sites-repairs.csv"]))
    examples = set(by_site(rejected))
    calls.require(patterns | repairs | examples == pending and
                  len(patterns) + len(repairs) + len(examples) == len(pending),
                  "overlap or omission in the unproved safety partition")


def build(indexes, ops, edges, term_map, names):
    proofs = [ROOT + "." + n for n in re.findall(r"^theorem ([\w.]+)\b", Path(BASE + ".lean").read_text(), re.M)]
    lines = ["import " + BASE, "", "namespace " + ROOT, "open Concrete Total",
             "set_option maxRecDepth 18000", "set_option maxHeartbeats 3500000",
             "set_option backward.match.sparseCases false", "set_option Elab.async false", ""]
    targets = defaultdict(list)
    repairs = by_site(indexes["sites-repairs.csv"])
    for key, item in by_site(indexes["sites-open.csv"]).items():
        if item["role"] == "conclusion" or key in repairs:
            continue
        calls.require(item["role"] == "guard" and item["slot"] == "condition", "unexpected residual call")
        targets[key[0], key[1]].append(item)
    entries = []
    proved = {}
    symbols = {r["function"]: r["symbol"] for r in calls.table("totality.csv")}
    for rule, (_, clause, _) in zip(calls.table("rules.csv"), calls.constructors(Path("JTyped.lean")), strict=True):
        constructor, binders, _, _, _ = clause
        steps = list(calls.schedule(rule, clause))
        terms = term_map(ops, edges, calls.bind({}, binders))
        result = terms.start(*steps[-1])
        used = set().union(*(names(c.text) for c in result.children[:-1]))
        for i, role, syntax in steps[:-1]:
            expr = terms.start(i, role, syntax)
            for item in targets[constructor, str(i)]:
                calls.require(role == "guard", "new guard order")
                bad, ty, kind, args, claim, body = rejection(item, terms, used, binders, names, symbols)
                signature = args, claim
                if signature not in proved:
                    theorem = f"reject_{len(proved) + 1:04d}"
                    proofs.append(ROOT + "." + theorem)
                    proved[signature] = str(len(lines) + 1), proofs[-1]
                    lines.extend([f"theorem {theorem}{args} : {claim} := by", *body, ""])
                line, proof = proved[signature]
                record = {k: v for k, v in item.items() if k != "status"}
                entries.append(dict(record, binding=kind, candidate=bad, type=ty, module=MODULE,
                                    lean_line=line, proof=proof, status="candidate_failure"))
            used.update(names(expr.text))
    partition(indexes, entries)
    calls.require(len(proofs) == len(set(proofs)), "duplicate rejection name")
    lines.extend(["end " + ROOT, ""])
    sources = {MODULE + ".lean": "\n".join(lines), AUDIT + ".lean": f"import {MODULE}\n" +
               "".join("#print axioms " + n + "\n" for n in proofs)}
    return sources, entries, proofs
