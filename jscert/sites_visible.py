"""Forward transfer through actual JExecution rule instances.

Each generated family theorem proves the children's input checks (left
to right) and the parent's output check. Its induction hypothesis is
pointwise preservation at a *specific* child conditional on clean
inputs. Only hypotheses of earlier children may justify a child input.
The four boolean coercions exclude symbols on the matching input and
the eval parser is external. These are not assumptions on the answer.
"""
from collections import defaultdict
from pathlib import Path
import re

import calls
import sites_forward
import sites_rep

BASE = "JSiteVisible"
RULES = BASE + "Rules"
TREE = BASE + "Tree"
AUDIT = BASE + "Audit"
TABLE = "sites-visible.csv"
NS = "JsProof.JSCert.Typed.Total.Site.Visible"
WIDTH = 4
INPUTS = {
    "red_expr_object_3_get": ("repair_get_child v0 v3 v4 v5 v6 v7 i3 gextra1 g1", {"i3", "gextra1", "g1"}),
    "red_expr_object_3_set": ("repair_set_child v0 v3 v4 v5 v6 v7 i3 gextra1 g1", {"i3", "gextra1", "g1"}),
    "red_spec_call_global_eval_1_string_parse": (
        "repair_eval_enter cfg v0 v1 v2 v4 v5 i3 g1 gextra1 table", {"i3", "g1", "gextra1", "table"}),
}
SPECIAL = {
    "red_spec_to_boolean": "scope i3 v2 rfl",
    "red_spec_to_descriptor_1c": "scope i3 rfl v1 v4 v3 v6 (.inl rfl)",
    "red_spec_to_descriptor_2c": "scope i3 rfl v1 v4 v3 v6 (.inr (.inl rfl))",
    "red_spec_to_descriptor_4c": "scope i3 rfl v1 v4 v3 v6 (.inr (.inr rfl))",
}
EXTENSIONS = {"red_spec_construct_implementation", "red_spec_call_implementation"}


def supported(evidence, allowed, where):
    """Reject unknown, future and representation-only dependencies."""
    calls.require(evidence is not None, f"{where}: no evidence")
    present = set(re.findall(r"\b(?:[iegd]\d+|gextra\d+|scope|table)\b", evidence.proof))
    calls.require(present <= allowed and evidence.dependencies <= allowed,
                  f"{where}: unavailable dependencies {(present | evidence.dependencies) - allowed}")


def prove(api, solver, terms, rule, args, reference):
    name, binders, guards, _, children = args
    calls.require(name == rule["constructor"], f"unmatched active rule {name}")
    schedule = list(calls.schedule(rule, args, reference[name]))
    goal = terms.start(*schedule[-1])
    solver.start(goal)
    calls.require(bool(solver.conversion) == (name in SPECIAL), f"{name}: conversion coverage")
    if solver.conversion:
        x, _ = solver.conversion
        clean = solver.known[x]
        calls.require(clean.dependencies == {"i3"}, f"{name}: conversion not projected from code")
        proof = f"(convert {x} {clean.proof} ({SPECIAL[name]}))"
        solver.conversion = x, api.Fact(proof, frozenset({"e3", "i3"}))
    available = {f"i{i}" for i in range(1, len(goal.children))}
    if name in SPECIAL:
        available.update({"scope", "e3"})
    if name == "red_spec_call_global_eval_1_string_parse":
        available.add("table")
    path, guard_ids, earlier, used, lines = [], [], [], set(), []
    for i, role, tree in schedule[:-1]:
        expression = terms.start(i, role, tree)
        solver.add(expression)
        solver.close()
        if role == "child":
            pieces = []
            for j, arg in enumerate(expression.children[:-1], 1):
                evidence = solver.known.get(arg.text)
                if not evidence and j == 3 and name in INPUTS:
                    proof, deps = INPUTS[name]
                    evidence = api.Fact(f"({proof}).2", frozenset(deps))
                supported(evidence, available, f"{name}:child{i}.{j}")
                pieces.append(evidence.proof)
                used.update(evidence.dependencies)
                path.append(f"{i}.{j}=" + "+".join(sorted(evidence.dependencies)))
            calls.require(len(pieces) == 3, f"{name}: unknown child arity")
            lines.append(f"    have h{i} : Inputs {expression.text} := ⟨{', '.join(pieces)}⟩")
            calls.require(len(earlier) < 2, f"{name}: unknown length")
            select = "second" if earlier else "head"
            out = expression.children[-1].text
            lines.append(f"    have d{i} : {out}.val.ok = true := {select} prior h{i}")
            # Bind a single projected fact after h_i. This also keeps kernel
            # checking linear when the same child is used many times.
            solver.offer(expression.children[-1], api.Fact(f"d{i}", frozenset({f"d{i}"})))
            earlier.append((i, expression.children[-1].text))
            available.add(f"d{i}")
        else:
            calls.require(role == "guard", f"{name}: unexpected {role}")
            guard_ids.append(f"g{i}")
            available.add(f"g{i}")
            solver.accept(i, role, expression)
    calls.require(len(earlier) == len(children) and len(guard_ids) == len(guards),
                  f"{name}: incomplete premises")
    value = goal.children[-1]
    solver.add(value)
    solver.close()
    direct = next((i for i, x in earlier if value.text == x), None)
    if direct:
        mode = "return_child"
        result = f"d{direct}"
        deps = {f"d{direct}"}
    elif name in EXTENSIONS:
        mode, result = "disabled", "False.elim (disabled v2 g1)"
        deps = {"g1"}
    elif name == "red_spec_abort":
        mode, result = "abort", "abort_reply α v2 v4 g1"
        deps = {"g1"}
    else:
        mode = "construct"
        evidence = solver.evidence(value)
        supported(evidence, available, f"{name}:output")
        result = evidence.proof
        deps = evidence.dependencies
    used.update(deps)
    children_ok = ["noneReady", "oneReady", "twoReady"][len(earlier)]
    children_ok += "".join(f" h{i}" for i, _ in earlier)
    lines.append(f"    exact ⟨{result}, {children_ok}⟩")
    body = ["  (fun " + " ".join([*(b[0] for b in binders), *guard_ids, "scope", "entry", "prior"]) + " => by"]
    for i, arg in enumerate(goal.children[:-1], 1):
        if f"i{i}" in used:
            part = "entry" if len(goal.children) == 2 else ("entry.1", "entry.2.1", "entry.2.2")[i-1]
            body.append(f"    have i{i} : {arg.text}.val.ok = true := {part}")
    for line in lines:
        m = re.search(r"\bhave (d\d+) :", line)
        if not m or m[1] in used:
            body.append(line)
    variables = set(re.findall(r"\b(?:v\d+|α|g(?:extra)?\d+|scope|entry|prior)\b", "\n".join(body[1:])))
    body[0] = re.sub(r"\b(?:v\d+|α|g(?:extra)?\d+|scope|entry|prior)\b",
                     lambda m: m[0] if m[0] in variables else "_" + m[0], body[0])
    body[-1] += ")"
    order = [(("g" if role == "guard" else "d") + str(i)) for i, role, _ in schedule[:-1]]
    return body, dict(constructor=name, source_order=rule["premise_order"], revised_order=";".join(order),
                      children=str(len(earlier)), ordered_inputs=";".join(path),
                      result=mode, result_uses=";".join(sorted(deps)),
                      restriction="ordinary" if "e3" in used else "parser" if "table" in used else "")


def blocks(api, revised=Path("JExecution.lean")):
    entries = calls.table("totality.csv")
    ops = calls.signatures(entries)
    edges = calls.coercions(ops)
    totals = {r["function"]: r for r in entries}
    projection = sites_rep.Projection(ops)
    source = calls.constructors(revised)
    reference = {a[0]: a[2] for _, a, _ in calls.constructors(Path("JTyped.lean"))}
    closure = sites_forward.Closure()
    for rule, (family, args, _) in zip(calls.table("rules.csv"), source, strict=True):
        terms = api.TermMap(ops, edges, calls.bind({}, args[1]), ("canPropagate", "validEvalFlag"))
        solver = api.Composition(totals, projection, closure, terms.env)
        solver.execution = True
        block, row = prove(api, solver, terms, rule, args, reference)
        yield family, block, row


def header(imports):
    return [*("import " + v for v in imports), "", f"namespace {NS}", "open Concrete Objects Values",
            "set_option maxRecDepth 18000", "set_option maxHeartbeats 7000000",
            "set_option backward.match.sparseCases false", "set_option Elab.async false", ""]


def statement(name, target, has_parser):
    table = "table" if has_parser else "_table"
    elim = " by\n  cases step with" if target == "Applies" else (
        f"\n  Execution.{target}.rec (motive := fun g xs _ => Transfer g xs)")
    return [f"theorem {name} {{cfg : Input}} {{g : Judgment}} {{xs : List Judgment}}",
            f"    ({table} : ParserOK cfg) (step : Execution.{target} cfg g xs) : Transfer g xs :={elim}"]


def build(api):
    units, groups, index, names = {}, defaultdict(list), [], []
    for family, block, row in blocks(api):
        groups[family].extend(block)
        index.append(dict(family=family, **row, proof=f"{NS}.transfer{family}"))
    families = [f"Family{i:02d}" for i in range(40)]
    calls.require(list(groups) == families, "unexpected family order")
    imports, dispatch = [], []
    for i in range(0, len(families), WIDTH):
        batch = BASE + f"{i:02d}"
        imports.append(batch)
        lines = header([BASE])
        for family in families[i:i+WIDTH]:
            name = "transfer" + family
            names.append(name)
            parser = any(" table" in line for line in groups[family])
            lines += [*statement(name, family, parser), *groups[family], "  step", ""]
            dispatch.append(f"  | use{family} r => exact {name} table r")
        units[f"{batch}.lean"] = "\n".join(lines + [f"end {NS}", ""])
    units[f"{RULES}.lean"] = "\n".join([*header(imports), *statement("transferRule", "Applies", True),
                                      *dispatch, "", f"end {NS}", ""])
    names += """
        convert symbol_fault permitted scope_of_input disabled abort_reply combine
        noneReady oneReady twoReady head second transferRule unpack inspect
        scopedBlock checked scheduled default_checked scoped_inputs checked_inputs
        foreign_iff encounter_focus split_scope execution_iff machine_iff justified
    """.split()
    qualified = [NS + "." + name for name in names]
    units[AUDIT + ".lean"] = "\n".join([
        "import " + TREE, *("#print axioms " + name for name in qualified), ""])
    return units, index, qualified
