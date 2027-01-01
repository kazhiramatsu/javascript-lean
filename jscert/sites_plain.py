"""Internal ES5 symbol exclusion, proved in corrected premise order.

This computes proof terms over the kernel-checked constructors. It does
not trust the raw constructors to make well-formed values. Each positive
guard argument is read back from a *previous* premise, or the step fails.
"""
from collections import defaultdict
from pathlib import Path
import re
import sys

import calls
import sites_forward
import sites_rep
import sites_plain_ops
import sites_visible

NS = "JsProof.JSCert.Typed.NoSymbols"
BASE = "JSitePlain"
TABLE = "sites-plain.csv"

# Successful guards and the positions whose contents actually flow.
# Positions are zero-based, in the typed argument vector.
QUERIES = {
    "object_method_4": ("objectMethod", [1], [3]),
    "object_binds_3": ("objectBound", [0], [2]),
    "object_proto_3": ("objectProto", [0], [2]),
    "object_prim_value_3": ("objectValue", [0], [2]),
    "callable_3": ("callFound", [0], [2]),
    "ref_is_value_2": ("refValue", [0], [1]),
    "ref_is_env_record_2": ("refEnvironment", [0], [1]),
    "object_property_4": ("propertyFound", [0], [3]),
    "object_set_property_5": ("written", [0, 3], [4]),
    "object_rem_property_4": ("erased", [0], [3]),
    "object_heap_set_extensible_4": ("changedSlot", [1], [3]),
    "env_record_binds_3": ("fromEnv", [0], [2]),
    "decl_env_record_binds_4": ("fromDecl", [0], [2, 3]),
    "arguments_first_and_rest_2": ("splitArgs", [0], [1]),
    "arguments_from_2": ("fromArgs", [0], [1]),
    "ZNth_3": ("nthArg", [1], [2]),
}

LEAVES = dict((f".t_{s}", f"bounded_{s}") for s in
              "bool string number int object_loc prim prealloc attributes_accessor native_error preftype math bits".split())
INVERSE = set("""
    out_void_1 out_ter_2 res_normal_1 resvalue_value_1 resvalue_ref_1 ret_2 specret_val_2
    vret_2 dret_2 sym38 sym42 sym47 attributes_data_of_1 full_descriptor_some_1
    value_prim_1 prim_string_1 LibList_append_2 sym41 res_intro_3 res_break_1 res_continue_1 res_return_1 res_throw_1
""".split())

SELECTION = {
    "alt0": [1],
    "alt1": [1],
    "decl_env_record_rem_2": [0],
    "descriptor_intro_6": [0],
    "descriptor_intro_data_4": [0],
    "attributes_data_intro_4": [0],
    "attributes_data_with_value_2": [1],
    "attributes_with_configurable_2": [0],
    "attributes_data_with_writable_2": [0],
    "descriptor_with_get_2": [0],
    "descriptor_with_set_2": [0],
    "descriptor_with_configurable_2": [0],
    "descriptor_with_enumerable_2": [0],
    "descriptor_with_writable_2": [0],
    "descriptor_with_value_2": [1],
    "attributes_accessor_get_1": [],
    "attributes_accessor_set_1": [],
    "type_of_1": [],
    "mutability_of_bool_1": [],
    "object_new_2": [1],
    "object_set_extensible_2": [0],
    "object_with_extension_2": [0],
    "object_set_proto_2": [0],
}
REQUIRE_OK = set("alt0 alt1 attributes_data_intro_constant_1 LibList_append_2 sym41 object_alloc_2 descriptor_value_1".split())
REQUIRE_OK.update(f for f in SELECTION if f.startswith(("attributes_", "descriptor_")))
REQUIRE_OK.discard("descriptor_intro_6")
REQUIRE_OK.update("descriptor_of_attributes_1 attributes_data_of_descriptor_1 attributes_data_value_1 attributes_update_2 attributes_data_intro_all_true_1".split())


def val(x):
    return x.text + ".val"


def positions(f, n):
    return SELECTION.get(f, list(range(n)))


def combine(xs):
    return "⟨" + ", ".join(xs) + "⟩" if len(xs) > 1 else xs[0]


def type_str(t):
    return t if isinstance(t, str) else calls.show(t)


class Plan:
    """Construct local shared terms and drop unused terms transitively."""
    def __init__(self, api, solver, routes, name):
        self.api, self.solver, self.routes, self.name = api, solver, routes, name
        self.known, self.lines, self.evidence = {}, [], {}
        self.missing, self.reads = set(), []
        self.allowed = {"entry", "before"}
        if name == "red_spec_call_global_eval_1_string_parse":
            self.allowed.add("table")
        self.sources, self.ordered = [], []
        self.inputs = {}
        self.tried = set()

    def record(self, id_, typ, proof, mark=""):
        self.evidence[id_] = proof
        self.lines.append((id_, f"    have {id_} : {typ} := {proof}", mark))
        return id_

    def used(self, proof):
        # A result is bound only after its inputs have been established.
        # Keep the child label in the ledger rather than inlining later
        # conclusions through the induction hypothesis.
        if m := re.fullmatch(r"\((?:firstChild|later) prior h(\d+)\)\.[12]", proof):
            return {"d" + m[1]}
        refs = re.findall(r"\b(?:[idzh]\d+|g(?:extra)?\d+|scope|table|before|entry|prior)\b", proof)
        deps = set()
        for ref in refs:
            if ref in self.evidence:
                deps.update(self.used(self.evidence[ref]))
            else:
                deps.add(ref)
        return deps

    def trace(self, place, proof):
        deps = self.used(proof)
        calls.require(deps <= self.allowed, f"{self.name} {place}: missing {deps-self.allowed}")
        self.sources.append(place + "=" + "+".join(sorted(deps)))

    def let(self, x, proof, mark=""):
        return self.record(f"z{len(self.lines)}", f"Free {val(x)}", proof, mark)

    def route(self, x):
        row = self.solver.totals[x.fn]
        i = self.routes[row["symbol"], len(x.children)]
        return f'r{i}', row["route"]

    def node_call(self, x, name):
        row = self.solver.totals[x.fn]
        route = self.route(x)[0]
        args = "[" + ",".join(map(val, x.children)) + "]"
        return f'{name} (k:="{row["symbol"]}") (xs:={args}) {route}'

    def offer(self, x, proof):
        if x.text in self.known or "local" in x.text:
            return
        self.known[x.text] = proof
        if x.kind == "show":
            self.offer(x.children[0], proof)
            return
        if not (x.fn and x.children and (self.route(x)[1] == "node" or x.fn in INVERSE)):
            return
        ok = self.solver.known.get(x.text)
        if not ok:
            return
        if self.route(x)[1] == "node":
            fn = self.node_call(x, "projected")
        else:
            fn = "@expose_" + x.fn + " " + " ".join([*x.types, *(c.text for c in x.children)])
            if x.fn in ("sym47", "sym38", "sym41", "LibList_append_2"):
                fn += " rfl"
        ty = "FreeList [" + ",".join(map(val, x.children)) + "]"
        result = self.record(f"z{len(self.lines)}", ty, f"{fn} {ok.proof} {proof}", "expose:" + x.fn)
        for i, c in enumerate(x.children):
            if c.text not in self.known:
                self.offer(c, result + ".2" * i + ".1")

    def build(self, x):
        f, t = x.fn, x.text
        if t in self.known:
            return self.known[t]
        if "local" in t or t in self.tried:
            return
        self.tried.add(t)
        ok = self.solver.known.get(t)
        kind = self.solver.totals[f]["result"] if f else type_str(self.solver.leaves.get(t, ""))
        tag = ""
        if x.kind == "show":
            h = self.build(x.children[0])
            if not h:
                return
            self.known[t] = h
            return h
        if ok and (self.inputs.get(t) == "(.seq .t_string)" or f == "prog_vardecl_1"):
            proof = f"bounded_strings {t} {ok.proof}"
            tag = "bound:strings"
        elif kind in LEAVES and ok:
            proof = f"{LEAVES[kind]} {t} {ok.proof}"
            tag = "bound:" + kind
        elif x.kind == "choose":
            p, left, right = x.children
            a, b = self.build(left), self.build(right)
            if not (a and b):
                return
            proof = f"eitherFree {p.text} {left.text} {right.text} {a} {b}"
        elif t.startswith("(abnormal ") and len(x.children) == 1:
            a = self.build(x.children[-1])
            if not a:
                return
            proof = "node ⟨" + a + ",trivial⟩"
        elif f:
            if f in REQUIRE_OK and not ok:
                self.missing.add(("missing ok", t))
                return
            args = [self.build(x.children[i]) for i in positions(f, len(x.children))]
            if not all(args):
                return
            if self.route(x)[1] == "node":
                proof = self.node_call(x, "assembled") + " " + combine([*args, "trivial"])
            else:
                clean = [ok.proof] if f in REQUIRE_OK else []
                if f == "LibList_append_2":
                    clean.insert(0, "rfl")
                proof = " ".join(["@make_" + f, *x.types, *(c.text for c in x.children), *clean, *args])
                tag = "make:" + f
        else:
            return
        self.known[t] = self.let(x, proof, tag)
        return self.known[t]

    def accept(self, guard, h):
        if guard.kind == "∧":
            for j, child in enumerate(guard.children, 1):
                self.accept(child, h + f".{j}")
        if self.name == "red_spec_object_define_own_prop_6a_accept" and h == "g2":
            self.offer(self.api.Expr("v6", []), self.let(self.api.Expr("v6", []),
                       "swapFree v5 v6 " + self.solver.known["v5"].proof + " g2", "swap"))
        if guard.kind == "holds":
            test = guard.children[0]
            if spec := QUERIES.get(test.fn):
                name, ins, outs = spec
                self.reads.append((name, [test.children[i] for i in ins], [test.children[i] for i in outs],
                                   [*(x.text for x in test.children), h]))
        elif fields := sites_forward.branch_outputs(guard):
            name, x, results = fields
            self.reads.append((name + "Free", [x], results, [x.text, *(a.text for a in results), self.solver.known[x.text].proof, h]))
        elif guard.kind == "canonicalStringBox":
            calls.require(self.name == "red_spec_construct_string_2" and
                          guard.text == "(canonicalStringBox v6 v7)", f"unexpected string-box guard {guard.text}")
            self.offer(self.api.Expr("v7", []), self.let(self.api.Expr("v7", []),
                       "boxFree v6 v7 " + h + " " + self.known["v6"], "box"))
        elif guard.kind == "parses":
            self.offer(guard.children[-1], self.let(guard.children[-1], "parsedFree table.2 gextra1 " + h))

    def close(self):
        while True:
            n = len(self.known)
            self.tried.clear()
            for a, b, eq in self.solver.equalities:
                if a.text not in self.known and (q := self.build(b)):
                    self.offer(a, self.let(a, f"moved {eq.proof} {q}"))
            for name, inputs, outputs, prefix in self.reads:
                if all(x.text in self.known for x in outputs):
                    continue
                args = [self.build(x) for x in inputs]
                if all(args):
                    term = " ".join([name, *prefix, *args])
                    for j, x in enumerate(outputs, 1):
                        if x.text not in self.known:
                            proof = term if len(outputs) == 1 else f"({term}).{j}"
                            self.offer(x, self.let(x, proof, "read:" + name))
            if len(self.known) == n:
                break

    def need(self, x):
        self.close()
        if got := self.build(x):
            return got
        def visit(y):
            if y.text in self.known:
                return
            if y.fn:
                for i in positions(y.fn, len(y.children)):
                    visit(y.children[i])
            elif y.kind in ("show", "choose", "abnormal"):
                for z in y.children[1 if y.kind != "show" else 0:]:
                    visit(z)
            else:
                self.missing.add(("needed", y.text))
        visit(x)
        self.missing.add(("goal", x.text))
        return "missing"


def prove(api, solver, terms, routes, rule, args, reference):
    name, binders, guards, _, children = args
    calls.require(name == rule["constructor"], f"unmatched active rule {name}")
    schedule = list(calls.schedule(rule, args, reference[name]))
    goal = terms.start(*schedule[-1])
    solver.start(goal)
    plan = Plan(api, solver, routes, name)
    plan.inputs = {k: type_str(v) for k, v in terms.env.items()}
    calls.require(bool(solver.conversion) == (name in sites_visible.SPECIAL), f"{name}: conversion coverage")
    if solver.conversion:
        x, _ = solver.conversion
        clean = solver.known[x]
        proof = f"(Visible.convert {x} {clean.proof} ({sites_visible.SPECIAL[name]}))"
        solver.conversion = x, api.Fact(proof, frozenset({"e3", "i3"}))
        plan.record("scope", "Visible.Scope " + goal.text, "before_scope before")
    for i, x in enumerate(goal.children[:-1], 1):
        access = "" if len(goal.children) == 2 else [".1", ".2.1", ".2.2"][i-1]
        plan.record("i" + str(i), val(x) + ".ok = true", "entry" + access)
        plan.offer(x, "before" + access)
    earlier, guards_used = [], []
    for i, role, tree in schedule[:-1]:
        x = terms.start(i, role, tree)
        solver.add(x)
        solver.close()
        if role == "child":
            checks, proofs = [], []
            for j, arg in enumerate(x.children[:-1], 1):
                ok = solver.known.get(arg.text)
                if not ok and j == 3 and name in sites_visible.INPUTS:
                    proof, deps = sites_visible.INPUTS[name]
                    ok = api.Fact(f"({proof.replace(' table', ' table.1')}).2", frozenset(deps))
                calls.require(ok is not None, f"{name}: child {i} input {j}")
                checks.append(ok.proof)
                proofs.append(plan.need(arg))
            for j, (ok, proof) in enumerate(zip(checks, proofs, strict=True), 1):
                plan.trace(f"{i}.{j}", combine([ok, proof]))
            plan.ordered.append(f"d{i}")
            plan.allowed.add(f"d{i}")
            hid = plan.record(f"h{i}", "Ready " + x.text, combine([combine(checks), combine(proofs)]))
            select = "later" if earlier else "firstChild"
            out = x.children[-1]
            plan.record(f"d{i}", val(out) + ".ok = true", f"({select} prior {hid}).1")
            solver.offer(out, api.Fact(f"d{i}", frozenset({f"d{i}"})))
            plan.offer(out, plan.let(out, f"({select} prior {hid}).2"))
            earlier.append((i, out.text))
        else:
            calls.require(role == "guard", f"{name}: {role}")
            guards_used.append(f"g{i}")
            plan.ordered.append(f"g{i}")
            plan.allowed.add(f"g{i}")
            solver.accept(i, role, x)
            plan.accept(x, f"g{i}")
    calls.require(len(earlier) == len(children) and len(guards_used) == len(guards), f"{name}: arity")
    value = goal.children[-1]
    solver.add(value)
    solver.close()
    if name in sites_visible.EXTENSIONS:
        answer = "False.elim (Visible.disabled v2 g1)"
        plan.trace("disabled", answer)
    else:
        direct = next((i for i, text in earlier if value.text == text), None)
        if direct:
            clean = f"d{direct}"
        elif name == "red_spec_abort":
            clean = "Visible.abort_reply α v2 v4 g1"
        else:
            clean = solver.evidence(value).proof
        fitted = plan.need(value)
        next_ = ["noMore", "oneMore", "twoMore"][len(earlier)] + "".join(f" h{i}" for i, _ in earlier)
        plan.trace("result", combine([clean, fitted]))
        answer = combine([combine([clean, fitted]), next_])
    used = [f"    exact {answer}"]
    tags = set()
    for label, line, tag in reversed(plan.lines):
        if re.search(rf"\b{label}\b", "\n".join(used)):
            used.append(line)
            if tag:
                tags.add(tag)
    names = set(re.findall(r"\b(?:v\d+|α|g(?:extra)?\d+|before|entry|prior|table)\b", "\n".join(used)))
    parameters = [*(b[0] for b in binders), *guards_used, "entry", "before", "prior"]
    head = "  (fun " + " ".join(k if k in names else "_" + k for k in parameters) + " => by"
    lines = [head, *reversed(used)]
    lines[-1]+=")"
    row = dict(revised_order=";".join(plan.ordered), sources=";".join(plan.sources),
               scope="projected" if name in sites_visible.SPECIAL else "",
               parser="external" if "table" in names else "", transfers=";".join(sorted(tags)))
    calls.require(("table" in names) == ("table" in plan.allowed), f"{name}: table evidence")
    return lines, row, plan.missing


def blocks(api, revised=Path("JExecution.lean")):
    entries = calls.table("totality.csv")
    ops = calls.signatures(entries)
    edges = calls.coercions(ops)
    totals = {r["function"]: r for r in entries}
    projection = sites_rep.Projection(ops)
    source = calls.constructors(revised)
    reference = {a[0]: a[2] for _, a, _ in calls.constructors(Path("JTyped.lean"))}
    closure = sites_forward.Closure()
    routes = {(r["symbol"], int(r["arity"])): i for i, r in enumerate(calls.table("operations.csv"))}
    for rule, (family, args, _) in zip(calls.table("rules.csv"), source, strict=True):
        terms = api.TermMap(ops, edges, calls.bind({}, args[1]), calls.EXECUTION_PREDICATES)
        solver = api.Composition(totals, projection, closure, terms.env)
        solver.execution = True
        block, row, missing = prove(api, solver, terms, routes, rule, args, reference)
        yield family, rule, block, row, missing


WIDTH = 2
RULES = BASE + "Rules"
AUDIT = BASE + "ClosureAudit"
TREE = BASE + "Tree"
BEFORE = tuple(BASE + v for v in ("Scalars", "Lists"))
SUPPORT = tuple(BASE + v for v in ("Apply", "Program", "Fields", "Descriptor", "Guard", "Transfer"))


def header(imports, extra=""):
    return [*("import " + v for v in imports), "", f"namespace {NS}", "open Concrete Total" + extra,
            "set_option maxRecDepth 18000", "set_option maxHeartbeats 125000",
            "set_option backward.match.sparseCases false", "set_option Elab.async false", ""]


def statement(name, target, has_parser):
    return [s.replace("ParserOK cfg", "Tables cfg") for s in sites_visible.statement(name, target, has_parser)]


def build(api):
    units, groups, index = {}, defaultdict(list), []
    for family, rule, block, row, missing in blocks(api):
        calls.require(not missing, f"{family} {rule['constructor']}: missing proofs {missing}")
        groups[family].extend(block)
        index.append(dict(family=family, constructor=rule["constructor"], source_order=rule["premise_order"],
                          **row, proof=f"{NS}.transfer{family}"))
    families = [f"Family{i:02d}" for i in range(40)]
    calls.require(list(groups) == families, "unexpected family order")
    units[BASE + "Ops.lean"] = "\n".join([*header([BASE + "Lists"]),
                                       *sites_plain_ops.build(sys.modules[__name__]), f"end {NS}", ""])
    imports, dispatch = [], []
    for i in range(0, len(families), WIDTH):
        batch = BASE + f"{i:02d}"
        imports.append(batch)
        lines = header([BASE + "Transfer"], " Total.Site Objects Values")
        for family in families[i:i + WIDTH]:
            name = "transfer" + family
            parser = any(" table" in line for line in groups[family])
            lines += [*statement(name, family, parser), *groups[family], "  step", ""]
            dispatch.append(f"  | use{family} r => exact {name} table r")
        units[f"{batch}.lean"] = "\n".join(lines + [f"end {NS}", ""])
    units[f"{RULES}.lean"] = "\n".join([*header(imports), *statement("transferRule", "Applies", True),
                                      *dispatch, "", f"end {NS}", ""])
    modules = [*BEFORE, BASE + "Ops", *SUPPORT, *imports, RULES, TREE]
    names = []
    for module in modules:
        filename = module + ".lean"
        text = units[filename] if filename in units else Path(filename).read_text()
        names.extend(NS + "." + name for name in re.findall(r"^theorem ([\w.]+)\b", text, re.M))
    calls.require(len(names) == len(set(names)), "duplicate plain theorem")
    units[AUDIT + ".lean"] = "\n".join(["import " + TREE, *("#print axioms " + n for n in names), ""])
    return units, index, names
