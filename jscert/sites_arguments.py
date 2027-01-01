"""Exact input domains for the open sites in the production relation.

For a guard call, use just the variables that are new at this premise
and the local quantified binders that this occurrence actually reads.
For a root pattern, start before matching and assume no premises. In
both cases prove an iff between call safety and the remaining variable
checks. Never assume the call under test or the answer. Counterexamples
to unconditional totality stay attached to the individual occurrences.
"""
from collections import defaultdict
from pathlib import Path
import json

import calls
import sites_execution
import sites_forward
import sites_rep
import sites_witness

BASE = "JSiteArgDomain"
TABLE = "sites-arguments.csv"
AUDIT = BASE + "Audit"
NS = "JsProof.JSCert.Typed.Total.Site.Arguments"
CHUNK = 150


def project(expr, variable, term, totals):
    """Return a proof of cleanliness only along strict argument edges."""
    if expr.text == variable:
        return term
    if expr.kind == "show":
        return project(expr.children[0], variable, term, totals)
    if expr.kind == "choose":
        # An unchosen branch is not evaluated. Inversion needs the same
        # variable to be read by each branch individually.
        left = project(expr.children[1], variable, "l", totals)
        right = project(expr.children[2], variable, "r", totals)
        if left and right:
            return f"(chosen {term} (fun l => {left}) (fun r => {right}))"
    if expr.fn and expr.children:
        key = json.dumps(totals[expr.fn]["symbol"], ensure_ascii=False)
        items = ",".join(a.text + ".val" for a in expr.children)
        proof = f"(inputs {key} [{items}] {term})"
        for arg in expr.children:
            path = project(arg, variable, f"(first {proof})", totals)
            if path:
                return path
            proof = f"(rest {proof})"
    return None


def forward(api, item, original, state, available, env):
    # Use a new local derivation for each occurrence. Local names may be
    # bound to different types on opposite sides of the same disjunction.
    local = api.Composition(state.totals, state.projection, state.closure, env)
    local.conversion = None

    def visit(x):
        if x.text in local.known:
            return
        if not x.fn and x.kind not in ("show", "choose"):
            v = x.text
            calls.require(v in env, f"unexpected variable {v}")
            if sites_witness.required(env[v]):
                evidence = api.Fact(f"(Witness.total {v} rfl)")
            elif v in available:
                evidence = state.known.get(v)
                if not evidence and (*original, v) == ("red_spec_object_define_own_prop_6a_accept", "3", "v6"):
                    evidence = api.Fact("(replaced v5 v6 g1 g2)", frozenset({"g1", "g2"}))
                calls.require(evidence, f"unestablished earlier binding {v} in {original}")
            else:
                evidence = api.Fact("a" + v, frozenset({"i_" + v}))
            local.offer(x, evidence)
            return
        for child in x.children[1:] if x.kind == "choose" else x.children:
            visit(child)
        if x.fn in ("sym41", "LibList_append_2"):
            op = "concat" if x.fn == "sym41" else "append"
            names = [arg.text for arg in x.children]
            facts = [local.known[name] for name in names]
            proof = api.apply(op, ["rfl", *names, *(v.proof for v in facts)])
            local.offer(x, api.derived(proof + ".2", *facts))
        else:
            local.forward(x)
        calls.require(x.text in local.known, f"not established: {x.text}")

    visit(item)
    return local.known[item.text]


def statement(api, row, terms, solver, binders, available, earlier, failure):
    key = api.key(row)
    arg = terms.terms[key[1:]]
    calls.require("Safe " + arg.text == row["goal"], f"argument mismatch: {key}")
    scoped = [*binders, *terms.scopes[key[1:]]]
    env = calls.bind({}, scoped)
    evidence = forward(api, arg, (row["constructor"], row["premise"]),
                       solver, available, env)
    variables = sorted(v[2:] for v in evidence.dependencies if v.startswith("i_"))
    prior = sorted(v for v in evidence.dependencies if not v.startswith("i_"))
    calls.require(variables and set(variables).isdisjoint(available), f"not a fresh condition: {key}")
    calls.require(all(v in earlier or v in ("i1", "i2", "i3") for v in prior), f"late facts: {key}")
    if row["role"] == "conclusion":
        calls.require(not prior and row["slot"] == "input" and not failure, f"late input: {key}")
    else:
        calls.require(row["role"] == "guard" and failure and failure["candidate"] in variables
                      and failure["proof"] == row["failure"], f"missing counterexample: {key}")
    arguments = " ∧ ".join(x + ".val.ok = true" for x in variables)
    condition = "".join(f" ({v} : {solver.conditions[v]})" for v in prior)
    needed = api.variable_names(arg.text + " " + evidence.proof + " " + condition)
    header = "".join(" " + calls.show(b) for b in scoped if b[0] in needed and b[0] != "α")
    if "α" in needed or "α" in header:
        header = " (α : Ty)" + header
    if "cfg" in needed:
        header = " (cfg : Input)" + header
    header += condition + " : " + row["goal"] + " ↔ " + arguments
    reverse = [project(arg, v, "h.2", solver.totals) for v in variables]
    calls.require(all(reverse), f"unread variable: {key}")

    def bundle(xs):
        return xs[0] if len(xs) == 1 else "⟨" + ", ".join(xs) + "⟩"

    body = ["  constructor", f"  · intro h; exact {bundle(reverse)}",
            f"  · rintro {bundle(['a' + v for v in variables])}",
            f"    exact safe {arg.text} {evidence.proof}"]
    return header, body, prior, variables


def claims(api, ledger, rejections, revised=Path("JExecution.lean")):
    entries = calls.table("totality.csv")
    ops = calls.signatures(entries)
    edges = calls.coercions(ops)
    totals = {r["function"]: r for r in entries}
    projection = sites_rep.Projection(ops)
    closure = sites_forward.Closure()
    rows = defaultdict(list)
    failures = {api.key(r): r for r in rejections}
    for r in ledger:
        if r["status"] == "open":
            rows[r["constructor"], r["premise"]].append(r)
    reference = {xs[0]: xs[2] for _, xs, _ in calls.constructors(Path("JTyped.lean"))}
    source = calls.constructors(revised)
    wanted = {name for name, _ in rows}
    for rule, (_, args, _) in zip(calls.table("rules.csv"), source, strict=True):
        name, binders, _, _, _ = args
        if name not in wanted:
            continue
        env = calls.bind({}, binders)
        terms = api.TermMap(ops, edges, env, ("canPropagate", "validEvalFlag"))
        solver = api.Composition(totals, projection, closure, env)
        solver.execution = True
        schedule = list(calls.schedule(rule, args, reference[name]))
        goal = terms.start(*schedule[-1])
        for r in rows.get((name, "0"), []):
            yield r, statement(api, r, terms, solver, binders, set(), set(), None)
        solver.start(goal)
        available = sites_execution.vars_of(schedule[-1][-1][:-1])
        earlier = set()
        for i, role, x in schedule[:-1]:
            expr = terms.start(i, role, x)
            solver.add(expr)
            solver.close()
            for r in rows.get((name, str(i)), []):
                yield r, statement(api, r, terms, solver, binders, available, earlier, failures.get(api.key(r)))
            earlier.add(("g" if role == "guard" else "d") + str(i))
            available |= sites_execution.vars_of(x)
            solver.accept(i, role, expr)


def build(api, ledger, rejections):
    compiled, modules, rows = {}, {}, []
    audited = [NS + "." + name for name in ("concat", "append", "chosen", "replaced")]
    seen = set()
    for row, (header, body, prior, variables) in claims(api, ledger, rejections):
        key = api.key(row)
        calls.require(key not in seen, f"duplicate argument proof: {key}")
        seen.add(key)
        unique = (header, *body)
        if unique not in compiled:
            unit = BASE + f"{len(compiled) // CHUNK:02d}"
            lines = modules.setdefault(unit, [
                "import " + BASE, "", "namespace " + NS, "open Concrete Objects Values",
                "set_option maxRecDepth 18000", "set_option maxHeartbeats 3200000",
                "set_option backward.match.sparseCases false", "set_option Elab.async false", ""])
            name = f"domain_{len(compiled) + 1:04d}"
            qualified = NS + "." + name
            audited.append(qualified)
            compiled[unique] = dict(module=unit, lean_line=str(len(lines)+1), proof=qualified)
            lines += ["theorem " + name + header + " := by", *body, ""]
        identity = {col: row[col] for col in api.CALL_COLUMNS}
        rows.append(dict(**identity, earlier=";".join(prior), variables=";".join(variables),
                         binding=row["candidate"], failure=row["failure"],
                         **compiled[unique], status="argument_iff"))
    calls.require(seen == {api.key(r) for r in ledger if r["status"] == "open"},
                  "incomplete production argument domains")
    sources = {unit + ".lean": "\n".join(lines + ["end " + NS, ""]) for unit, lines in modules.items()}
    sources[AUDIT + ".lean"] = "\n".join([
        *("import " + name for name in modules), "", *("#print axioms " + n for n in audited), ""])
    return sources, rows, audited
