"""Generate replayable local safety proofs from the checked helper ledger.

The solver is untrusted. Each entry emits a theorem with its exact call as
the goal, and a list of the source premises it uses. Closed terms and guard-
only terms have their own table. Input cleanliness or an induction hypothesis
about a previous child is a separate conditional result, never a closed proof.
"""
import argparse
import json
import re
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

import calls
import sites_rep
import sites_forward
import sites_bindings
import sites_guards
import sites_domains
import sites_abort
import sites_repair
import sites_dispatch
import sites_composition
import sites_witness
import sites_rejected
import sites_matching
import sites_execution
import sites_visible
import sites_plain
import sites_reach
import sites_edits
import sites_projection
import sites_prealloc
import sites_arguments


@dataclass(frozen=True)
class Fact:
    proof: str
    dependencies: frozenset = frozenset()

    @property
    def priority(self):
        tier = max(({"g": 1, "i": 2, "d": 3, "r": 4, "e": 5}[dep[0]] for dep in self.dependencies), default=0)
        return tier, len(self.dependencies), len(self.proof)


def derived(proof, *inputs):
    return Fact(proof, frozenset().union(*(item.dependencies for item in inputs)))


@dataclass
class Expr:
    text: str
    children: list
    fn: str = ""
    types: tuple = ()
    kind: str = ""


def apply(fn, args=()):
    return "(" + " ".join([fn, *args]) + ")"


def key(site):
    return tuple(site[col] for col in calls.KEY)


def variable_names(src):
    return set(re.findall(r"\b(?:v\d+|local\d+|α|cfg)\b(?!\s*:=)", src))


class TermMap:
    """Keep the occurrence positions and fully typed parenthesization."""
    def __init__(self, ops, edges, env, predicates=()):
        self.predicates = predicates
        self.ops, self.edges, self.env = ops, edges, env
        self.scopes = {}
        self.nodes = {}
        self.terms = {}

    def start(self, i, role, x):
        self.resolver = calls.Resolve(self.ops, self.edges, self.predicates)
        tree = self.resolver.tree(x, self.env, "Prop" if role == "guard" else "Judgment")
        self.location = str(i), role
        return self.visit(tree, ())

    def visit(self, node, path, scope=()):
        syntax = node.syntax
        if isinstance(syntax, list) and syntax[0] in ("∃", "∀") and node.children:
            scope = (*scope, *syntax[1:-2])
            calls.bind(self.env, scope)
        children = [self.visit(c, path + (i,), scope) for i, c in enumerate(node.children, 1)]
        position = ".".join(map(str, path))

        def op(fn, types, args, step):
            name = apply("@F." + fn, [*types, *(x.text for x in args)])
            expr = Expr(name, args, fn, tuple(types))
            origin = "explicit" if not step else "implicit"
            place = *self.location, position, origin, str(step)
            self.terms[place] = expr
            self.scopes[place] = scope
            return expr

        head = syntax[0] if isinstance(syntax, list) else None
        if isinstance(head, str) and head.startswith("F."):
            types = [self.resolver.resolve(v) for v in node.params.values()]
            value = op(head[2:], types, children, 0)
        else:
            tag = syntax[1] if isinstance(head, list) or (children and len(syntax) == 3) else head
            value = Expr(calls.show(syntax), children, kind=tag)
        for step, (target, fn) in enumerate(node.casts, 1):
            if fn:
                value = op(fn, [], [value], step)
            else:
                value = Expr(f"(show E {target} from {value.text})", [value], kind="show")
        self.nodes[(*self.location, path)] = value
        return value


def integer_witness(expr, known):
    if expr.fn == "sym45":
        return "1", Fact("unitInt")
    if expr.fn == "length_1":
        xs, = expr.children
        evidence = known.get(xs.text)
        if evidence:
            n = f"(Int.ofNat {xs.text}.val.args.length)"
            return n, derived(apply("lengthInt", [xs.text, evidence.proof]), evidence)
    return None


def concrete_witness(expr, known):
    if expr.text == "(@F.value_prim_1 (@F.undef_0))":
        return Fact(".undef undefValue")
    if expr.fn == "value_prim_1" and expr.children[0].fn == "prim_number_1":
        number = expr.children[0].children[0]
        if number.fn == "JsNumber_of_int_1":
            x, = number.children
            if witness := integer_witness(x, known):
                n, proof = witness
                value = f"(.primitive (.number (.ofInt {n})))"
                return derived(value + " " + apply("numberValue", [x.text, n, proof.proof]), proof)
    return None


def object_witness(expr, known):
    if expr.fn == "object_new_2":
        proofs = [known.get(arg.text) for arg in expr.children]
        if all(proofs):
            args = [c.text for c in expr.children] + [ev.proof for ev in proofs]
            return derived(apply("freshObject", args), *proofs)
    if expr.fn == "object_with_get_own_property_2":
        obj, key = expr.children
        prev, evidence = object_witness(obj, known), known.get(key.text)
        if prev and evidence:
            args = [obj.text, key.text, prev.proof, evidence.proof]
            return derived(apply("getterObject", args), prev, evidence)
    return None


def shape(expr, known):
    """Witnesses for concrete shape obligations, independent of Safe goals."""
    first, *rest = expr.children
    if expr.fn == "JsNumber_of_int_1":
        if witness := integer_witness(first, known):
            n, proof = witness
            return derived(n + " " + proof.proof, proof)
    if expr.fn in ("attributes_data_intro_4", "attributes_data_intro_all_true_1",
                   "descriptor_intro_data_4"):
        return concrete_witness(first, known)
    if expr.fn == "Forall_2" and first.fn == "eqSection_1":
        arg, = first.children
        if ev := known.get(arg.text):
            return derived(arg.text + ".val " + apply("equalTo", [arg.text, ev.proof]), ev)
    if expr.fn == "descriptor_intro_6":
        if first.fn == "None_0" and rest[0].text == "(@F.Some_1 .t_bool (@F.false_0))" and all(
                e.fn == "None_0" for e in rest[1:]):
            absent = "none (by rw [noneVal]; rfl)"
            return Fact(" ".join([absent, "(some false) (by rw [someFalse]; rfl)", *([absent] * 4)]))
    if expr.fn in ("object_with_get_own_property_2", "object_with_get_2", "object_for_array_2",
                   "object_set_extensible_2", "object_with_primitive_value_2"):
        return object_witness(first, known)
    return None


class Solver:
    """Finite closure of guard facts and vetted, directional rule instances.

    A fact always proves term.val.ok = true. Costs prefer fewer assumptions
    over shorter proof terms. No guard/child is available before its premise.
    """
    def __init__(self, totals, projection=None):
        self.execution = False
        self.projection = projection
        self.representations = {}
        self.totals = totals
        self.known, self.conditions, self.inputs = {}, {}, {}
        self.active, self.equalities, self.children = {}, [], []

    def represent(self, expr, proof):
        old = self.representations.get(expr.text)
        if old and old.priority <= proof.priority:
            return
        self.representations[expr.text] = proof
        self.changed = True
        for child, term in self.projection.children(expr, self.totals, proof.proof):
            self.represent(child, derived(term, proof))

    def offer(self, expr, proof):
        old = self.known.get(expr.text)
        if old is None or proof.priority < old.priority:
            self.known[expr.text] = proof
            self.changed = True

    def add(self, expr):
        for child in expr.children:
            self.add(child)
        if "local" not in expr.text and (expr.fn or expr.kind in ("show", "choose")):
            self.active[expr.text] = expr

    def descend(self, expr, evidence):
        if expr.kind == "show":
            self.offer(expr.children[0], evidence)
        elif expr.fn and expr.children:
            symbol = json.dumps(self.totals[expr.fn]["symbol"], ensure_ascii=False)
            xs = "[" + ",".join(x.text + ".val" for x in expr.children) + "]"
            parent = apply("inputs", [symbol, xs, evidence.proof])
            for child in expr.children:
                self.offer(child, derived(apply("first", [parent]), evidence))
                parent = apply("rest", [parent])

    def forward(self, expr):
        if expr.kind == "choose":
            p, left, right = expr.children
            a, b = self.known.get(left.text), self.known.get(right.text)
            if not (a and b):
                return
            self.offer(expr, derived(apply("alternatives",
                [p.text, left.text, right.text, a.proof, b.proof]), a, b))
            return
        if expr.fn == "attributes_accessor_intro_4":
            x, y, e, c = expr.children
            if x.text == y.text and e.fn == c.fn == "false_0":
                for a, b, eq in self.equalities:
                    if a.text == x.text and b.text == (
                            "(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_throw_type_error_0)))"):
                        proof = apply("strict_accessor_site", [x.text, eq.proof]) + ".2"
                        self.offer(expr, derived(proof, eq))
        evidence = [self.known.get(child.text) for child in expr.children]
        if not all(evidence):
            return
        if expr.kind == "show":
            self.offer(expr, evidence[0])
            return
        entry = self.totals[expr.fn]
        args = list(expr.types) + [c.text for c in expr.children]
        if entry["domain"] == "shape":
            extra = shape(expr, self.known)
            if not extra:
                if self.projection and (found := sites_rep.proof(
                        entry, expr, args, evidence, self.representations)):
                    term, used = found
                    self.offer(expr, derived(term, *used))
                return
            evidence.append(extra)
        args.extend(f.proof for f in evidence)
        self.offer(expr, derived(apply("@" + entry["theorem"], args) + ".2", *evidence))

    def close(self):
        self.changed = True
        while self.changed:
            self.changed = False
            for expr in self.active.values():
                self.forward(expr)
                if expr.text in self.known:
                    self.descend(expr, self.known[expr.text])
            for a, b, eq in self.equalities:
                if rep := self.representations.get(b.text):
                    self.represent(a, derived(apply("transferRep", [eq.proof, rep.proof]), eq, rep))
                proof = self.known.get(b.text)
                if proof:
                    self.offer(a, derived(apply("transfer", [eq.proof, proof.proof]), eq, proof))
            for child, hyp in self.children:
                args = [self.known.get(x.text) for x in child.children[:-1]]
                if all(args):
                    use = "previousAnswer " + hyp.proof if self.execution else hyp.proof + ".answer"
                    term = "(" + use + " ⟨" + ", ".join(p.proof for p in args) + "⟩)"
                    self.offer(child.children[-1], derived(term, hyp, *args))

    def hypothesis(self, label, condition):
        self.conditions[label] = condition
        return Fact(label, frozenset([label]))

    def start(self, goal):
        for j, expr in enumerate(goal.children[:-1], 1):
            self.add(expr)
            label = f"i{j}"
            self.offer(expr, self.hypothesis(label, expr.text + ".val.ok = true"))
            # The structural conversions expr -> ext_expr, etc. leave the
            # representation intact. Treat the source and target as the same
            # input, so no call can be justified by assuming its own safety.
            aliases = self.inputs[label] = {expr.text}
            if self.projection:
                rid = f"r{j}"
                self.inputs[rid] = aliases
                self.represent(expr, self.hypothesis(rid, "Fits " + expr.text))
            while expr.kind == "show":
                expr = expr.children[0]
                aliases.add(expr.text)
        self.close()

    def accept_guard(self, guard, evidence):
        if guard.kind == "∧":
            for index, child in enumerate(guard.children, 1):
                self.accept_guard(child, derived(evidence.proof + f".{index}", evidence))
        elif guard.kind == "=":
            a, b = guard.children
            self.equalities.append((a, b, evidence))
            self.equalities.append((b, a, derived(evidence.proof + ".symm", evidence)))
        elif guard.kind == "holds":
            self.offer(guard.children[0], derived(apply("positive", [evidence.proof]), evidence))

    def accept(self, i, role, expr):
        if role == "guard":
            self.accept_guard(expr, self.hypothesis(f"g{i}", expr.text))
        else:
            relation = "Previous" if self.execution else "Earlier"
            self.children.append((expr, self.hypothesis(f"d{i}", relation + " cfg " + expr.text)))

    def evidence(self, expr):
        fact = self.known.get(expr.text)
        if fact and all(expr.text not in self.inputs.get(k, ()) for k in fact.dependencies):
            calls.require(not re.fullmatch(r"i[123]", fact.proof), "direct input safety")
            return fact
        return None


class Composition(Solver):
    """Use existing shapes or those implied by a checked type and cleanliness."""
    def __init__(self, totals, projection, closure, env):
        super().__init__(totals, projection)
        self.closure = closure
        self.leaves = {x: t for x, t in env.items() if isinstance(t, str)}
        self.mandatory = {x for x, t in env.items() if sites_witness.required(t)}

    def add(self, expr):
        super().add(expr)
        # A clean typed witness is available even at its first occurrence.
        # This establishes no relation between it and a lookup result.
        if expr.text in self.mandatory:
            self.offer(expr, Fact(apply("Witness.total", [expr.text, "rfl"])))

    def offer(self, expr, proof):
        super().offer(expr, proof)
        if self.known[expr.text] is not proof:
            return
        ty = self.totals[expr.fn]["result"] if expr.fn else self.leaves.get(expr.text)
        if intro := sites_forward.TYPED.get(ty):
            self.represent(expr, derived(f"(Stored.{intro} {expr.text} {proof.proof})", proof))

    def start(self, goal):
        self.conversion = None
        if len(goal.children) == 4 and goal.children[2].fn == "spec_to_boolean_1":
            s, c, code, _ = goal.children
            x, = code.children
            condition = f"Invariant.At {s.text}.val {c.text}.val .t_ext_expr {code.text}.val"
            fact = self.hypothesis("e3", condition)
            term = apply("entryBool", [s.text, c.text, x.text, fact.proof])
            self.conversion = x.text, derived(term, fact)
        elif len(goal.children) == 4 and (previous := sites_forward.descriptor_payload(goal.children[2])):
            s, c, code, _ = goal.children
            route, heap, x, obj, desc = previous
            condition = f"Invariant.At {s.text}.val {c.text}.val (.request .t_descriptor) {code.text}.val"
            fact = self.hypothesis("e3", condition)
            term = apply("descriptorBool", [
                f"(.group27 .{code.fn})", route, s.text, c.text, heap.text,
                x.text, obj.text, desc.text, fact.proof])
            self.conversion = x.text, derived(term, fact)
        super().start(goal)
        if self.conversion:
            self.inputs["e3"] = self.inputs["i3"]

    def split_guard(self, p, left, right, evidence):
        # Project only matching branches of a previous guard. It is invalid
        # to reuse a single branch, or bind two different target variables.
        if left.kind == right.kind == "∧":
            pair = apply("branchAnd", [evidence.proof])
            for i, (x, y) in enumerate(zip(left.children, right.children, strict=True), 1):
                self.split_guard(p, x, y, derived(f"{pair}.{i}", evidence))
        elif left.kind == right.kind == "=":
            a, x = left.children
            b, y = right.children
            if a.text != b.text or a.text not in self.leaves:
                return
            choice = Expr(apply("choose", [p.text, x.text, y.text]), [p, x, y], kind="choose")
            self.add(choice)
            equation = apply("branchValue", [evidence.proof])
            self.equalities.append((a, choice, derived(equation, evidence)))

    def accept_guard(self, guard, evidence):
        if guard.kind == "choose":
            self.split_guard(*guard.children, evidence)
        elif case := sites_forward.branch_outputs(guard):
            name, source, outputs = case
            if ok := self.known.get(source.text):
                term = apply(name, [source.text, *(x.text for x in outputs), ok.proof, evidence.proof])
                for i, x in enumerate(outputs, 1):
                    part = term if len(outputs) == 1 else f"{term}.{i}"
                    self.offer(x, derived(part, ok, evidence))
        else:
            super().accept_guard(guard, evidence)

    def accessor(self, x):
        # Only the exact disjunction-excluding test on this value, with the
        # same state as is_callable, is enough for the accessor decoder.
        for name, condition in self.conditions.items():
            if name.startswith("g") and "is_callable_2" in condition:
                for state in self.leaves:
                    if condition == (f"(¬ (((F.is_callable_2 {state} {x.text}) = (F.false_0)) ∧ "
                                     f"({x.text} ≠ (F.undef_0))))"):
                        yield state, Fact(name, frozenset([name]))

    def descriptor(self, expr):
        kind = expr.fn.removeprefix("descriptor_with_").removesuffix("_2")
        if kind not in {"get", "set", "configurable", "enumerable", "writable", "value"}:
            return
        d, some = expr.children
        hd = self.known.get(d.text)
        if some.fn != "Some_1" or not hd:
            return
        x, = some.children
        fn = "update" + kind.title()
        if kind in {"get", "set"}:
            for state, guard in self.accessor(x):
                hs, hx = self.known.get(state), self.known.get(x.text)
                if hs and hx:
                    term = apply(fn, [state, x.text, d.text, hs.proof, hx.proof, hd.proof, guard.proof])
                    self.offer(expr, derived(term + ".2", hs, hx, hd, guard))
        elif hx := self.representations.get(x.text):
            term = apply(fn, [d.text, x.text, hd.proof, hx.proof])
            self.offer(expr, derived(term + ".2", hd, hx))

    def forward(self, expr):
        super().forward(expr)
        if rule := sites_forward.typed_rule(expr):
            name, operands = rule
            proofs = [self.known.get(x.text) for x in operands]
            if all(proofs):
                term = apply(name, [*(x.text for x in operands), *(p.proof for p in proofs)])
                self.offer(expr, derived(term + ".2", *proofs))
        if expr.fn.startswith("descriptor_with_"):
            self.descriptor(expr)
        if self.conversion and expr.fn == "convert_value_to_boolean_1":
            x, rep = self.conversion
            if expr.children[0].text == x:
                self.represent(expr, rep)
                self.offer(expr, derived(f"(SiteModel.Rep.clean {rep.proof})", rep))
        for term, evidence in self.closure.prove(expr, self):
            rep = derived(term, *evidence)
            self.represent(expr, rep)
            self.offer(expr, derived(f"(SiteModel.Rep.clean {term})", rep))


LEVELS = ["Closed", "Guard", "Input", "Child", "Representation"]
RANKS = [*LEVELS, "Entry"]


def raw_proof(site, solver):
    """Ground instances of the boundary theorems on the erased type tokens."""
    k = site["symbol"]
    if k in ("int", "value"):
        return Fact(site["totality"])
    if k == "@nil":
        return Fact('by apply total_nil_explicit; rw [total_value]; exact goodAtom "value"')
    if k == "asType" and site["type_args"] == ".t_int":
        return Fact('by apply total_asType; exact total_sym44.2; rw [total_int]; exact goodAtom "int"')
    if k == "asType" and site["type_args"] == ".t_value":
        value = solver.known.get("v6")
        if value:
            return derived(f'by apply total_asType; exact {value.proof}; rw [total_value]; exact goodAtom "value"', value)
    return None


def scoped(expr, declarations, solver):
    """Prove a guard subterm for *every* inhabitant of its local binders.

    All facts live in this one occurrence. Quantified names can recur with
    unrelated meanings in other subterms of the very same premise.
    """
    temp = Solver(solver.totals)
    temp.known = {expr: fact for expr, fact in solver.known.items()
                  if not any(v.startswith("local") for v in variable_names(expr + " " + fact.proof))}
    for name, typ in calls.bind({}, declarations).items():
        if sites_witness.required(typ):
            temp.known[name] = Fact(apply("Witness.total", [name, "rfl"]))

    def visit(x):
        if x.text in temp.known:
            return
        for child in x.children:
            visit(child)
        if x.fn or x.kind == "show":
            temp.forward(x)

    visit(expr)
    return temp.known.get(expr.text)


def obligation(site, terms, solver, binders, prior=None):
    if site["proof"]:
        return None
    scope = ()
    if site["origin"] == "elaboration":
        evidence = raw_proof(site, solver)
    else:
        expr = terms.terms[key(site)[1:]]
        calls.require("Safe " + expr.text == site["goal"], f"mismatched site: {key(site)}")
        known = solver.evidence(expr)
        if isinstance(solver, Composition) and (local := terms.scopes[key(site)[1:]]):
            calls.require(site["role"] == "guard", "expected scoped guard subterm")
            scope = tuple(b for b in local if b[0] in variable_names(expr.text))
            if scope:
                known = scoped(expr, scope, solver)
        evidence = derived(apply("safe", [expr.text, known.proof]), known) if known else None
    if evidence is None:
        return None
    goal = site["goal"]
    deps = sorted(evidence.dependencies)
    if site["role"] == "conclusion":
        if site["slot"] == "input":
            calls.require(all(k[0] in ("i", "r") for k in deps), f"late input: {key(site)}")
            if deps:
                calls.require("." in site["path"], f"self-dependent input: {key(site)}")
    elif prior is None:
        calls.require(all(k[0] in ("i", "r", "e") or int(k[1:]) < int(site["premise"]) for k in deps),
                      f"future premise: {key(site)}")
    if prior is not None:
        calls.require(all(k[0] in ("i", "r", "e") or k in prior for k in deps),
                      f"unavailable premise: {key(site)}")
    conditions = "".join(f" ({label} : {solver.conditions[label]})" for label in deps)
    # An earlier guard is the whole, scope-checked proposition supplied by
    # TermMap. No quantified fact escapes its proposition. The only
    # additional universal names belong to this exact occurrence.
    terms_used = variable_names(goal + " " + evidence.proof)
    if {n for n in terms_used if n.startswith("local")} != {b[0] for b in scope}:
        return None
    needed = terms_used | variable_names(conditions)
    variables = "".join(" " + calls.show(b) for b in (*binders, *scope)
                        if b[0] in needed and b[0] != "α")
    if "α" in needed or "α" in variables:
        variables = " (α : Ty)" + variables
    if "cfg" in needed:
        variables = " (cfg : Input)" + variables
    return RANKS[evidence.priority[0]], variables + conditions + " : " + goal, evidence.proof, deps


def candidates(rows, closure=None, *, execution=None):
    entries = calls.table("totality.csv")
    ops = calls.signatures(entries)
    edges = calls.coercions(ops)
    totals = {r["function"]: r for r in entries}
    projection = sites_rep.Projection(ops)
    by_key = defaultdict(list)
    for site in rows:
        by_key[site["constructor"], site["premise"], site["slot"] if site["role"] == "conclusion" else ""].append(site)
    original = Path("JTyped.lean")
    source = calls.constructors(original if execution is None else execution)
    reference, predicates = {}, ()
    if execution is not None:
        reference = {clause[0]: clause[2] for _, clause, _ in calls.constructors(original)}
        predicates = calls.EXECUTION_PREDICATES
    for rule, (_, expressions, _) in zip(calls.table("rules.csv"), source, strict=True):
        name, binders, _, _, _ = expressions
        terms = TermMap(ops, edges, calls.bind({}, binders), predicates)
        solver = Solver(totals, projection) if closure is None else Composition(totals, projection, closure, terms.env)
        solver.execution = execution is not None
        prior = set()
        schedule = list(calls.schedule(rule, expressions, reference.get(name)))
        goal = terms.start(*schedule[-1])
        solver.start(goal)
        for site in by_key[name, "0", "input"]:
            yield site, obligation(site, terms, solver, binders, prior)
        for i, role, x in schedule[:-1]:
            expr = terms.start(i, role, x)
            solver.add(expr)
            solver.close()
            for site in by_key[name, str(i), ""]:
                yield site, obligation(site, terms, solver, binders, prior)
            solver.accept(i, role, expr)
            prior.add(("g" if role == "guard" else "d") + str(i))
        solver.add(goal.children[-1])
        solver.close()
        for site in by_key[name, "0", "result"]:
            yield site, obligation(site, terms, solver, binders, prior)


NS = "JsProof.JSCert.Typed.Total.Site"
BASE = "JSiteBase"
CSV_FILES = ("sites-local.csv", "sites-conditional.csv", "sites-open.csv", "sites-summary.csv")
HEADER = [f"namespace {NS}", "open Concrete Objects Values",
          "set_option maxRecDepth 16000", "set_option maxHeartbeats 4000000"]
CHUNK = 360
TYPED_UNITS = (
    "JSiteTypedLayout", "JSiteTypedScan", "JSiteTypedAnnotate",
    "JSiteTypedProgram", "JSiteTypedShape", "JSiteTypedSteps", "JSiteTypedFields",
    "JSiteTypedNumbers", "JSiteTypedObjects", "JSiteTypedState", "JSiteTypedAddress",
    "JSiteTypedDeclarations", "JSiteTypedFlags", "JSiteTypedTree", "JSiteTypedStatements",
    "JSiteTypedStrings", "JSiteTypedValues", "JSiteTyped", "JSiteTypedRecord", "JSiteTypedReads",
)
SIDE_UNITS = {
    "JSiteCallerAudit": ("CallerSite", ("JSiteCaller", "JSiteCallerExamples")),
    "JSiteFaultAudit": ("FaultCollision", (
        "JSiteFaultLayout", "JSiteFaultSetup", "JSiteFaultExecution", "JSiteFaultResult", "JSiteFaultBoundary")),
    "JSiteInterceptAudit": ("Interception", ("JSiteIntercept",)),
}


DOMAIN_UNITS = {
    "JSitePlainAudit": ("NoSymbols", (
        "JSitePlain", "JSitePlainInput", "JSitePlainTerms", "JSitePlainHeap", "JSitePlainRead", "JSitePlainWrite")),
    "JSiteStringAudit": ("NoSymbols.StringBox", ("JSiteStringSeed", "JSiteStringAlloc", "JSiteStringLeak")),
}


DATA_UNITS = {
    "JSiteDataAudit": ("Invariant", ("JSiteData", "JSiteDataExact", "JSiteDataTyped")),
    "JSiteDataPolicyAudit": ("Invariant", (
        "JSiteDataPolicy", "JSiteDataKeep", "JSiteDataInitial", "JSiteDataResult")),
    "JSiteDataStepAudit": ("Invariant", (
        "JSiteDataGuard", "JSiteDataStep", "JSiteDataFields", "JSiteDataMake",
        "JSiteDataDefine", "JSiteDataSupply", "JSiteDataLengths", "JSiteDataChain")),
    "JSiteDataReadAudit": ("Invariant.PropertyRead", (
        "JSiteDataRead", "JSiteDataLimit", "JSiteDataOwn", "JSiteDataGlobal", "JSiteDataKey",
        "JSiteDataStatement", "JSiteDataChecked")),
    "JSiteDataAllAudit": ("Invariant.PropertyRead", (
        "JSiteDataExactRead", "JSiteDataAll", "JSiteDataKeys")),
    "JSiteDataRefAudit": ("Invariant.PropertyRef", ("JSiteDataRef",)),
    "JSiteDataRefGetAudit": ("Invariant.PropertyRef", (
        "JSiteDataRefResult", "JSiteDataRefGet", "JSiteDataRefExpr", "JSiteDataRefStmt")),
    "JSiteDataAccessAudit": ("Invariant.PropertyRef", (
        "JSiteDataAccessText", "JSiteDataAccessCheck", "JSiteDataAccessFinish", "JSiteDataAccessOrder",
        "JSiteDataAccessTarget", "JSiteDataAccessThis", "JSiteDataAccessMember", "JSiteDataAccessQuery")),
    "JSiteDataAccessAllAudit": ("Invariant.PropertyRead", (
        "JSiteDataAccessHosted", "JSiteDataAccessAll", "JSiteDataAccessMachine")),
    "JSiteDataAccessUseAudit": ("Invariant.PropertyRead", ("JSiteDataAccessUse",)),
    "JSiteProtoAudit": ("Invariant.Prototype", (
        "JSiteProtoWrite", "JSiteProtoEntry", "JSiteProtoCycle", "JSiteProtoCounter", "JSiteProtoInsert",
        "JSiteProtoFresh", "JSiteProtoSelectOnly", "JSiteProtoCreate", "JSiteProtoSafe", "JSiteProtoContrast")),
    "JSitePreallocUseAudit": ("Invariant.Preallocated", (
        "JSitePreallocArgs", "JSitePreallocCreate", "JSitePreallocChecked", "JSitePreallocUse")),
}


def append_audits(groups, sources, audits):
    for audit, (namespace, units) in groups.items():
        names = ["JsProof.JSCert.Typed." + namespace + "." + n for unit in units
                 for n in re.findall(r"^theorem ([\w.]+)\b", Path(unit + ".lean").read_text(), re.M)]
        calls.require(names and len(names) == len(set(names)), f"invalid {namespace} names")
        audits[audit] = names
        sources[audit + ".lean"] = f"import {units[-1]}\n" + "".join(
            "#print axioms " + n + "\n" for n in names)


def compile_sites():
    """A shared lemma can cover several identical calls, never a stronger goal."""
    rows = calls.check()
    uniques = {level: {} for level in LEVELS}
    selected = {}
    seen = set()
    for site, result in candidates(rows):
        k = key(site)
        calls.require(k not in seen, f"duplicate proof candidate {k}")
        seen.add(k)
        if not result:
            continue
        level, header, proof, deps = result
        calls.require(header.endswith(" : " + site["goal"]), k)
        candidates_for_level = uniques[level]
        if header not in candidates_for_level:
            name = level.lower() + f"_{len(candidates_for_level) + 1:04d}"
            candidates_for_level[header] = name, proof
        name, _ = candidates_for_level[header]
        selected[k] = level, name, deps
    calls.require(seen == {key(row) for row in rows}, "incomplete site partition")
    derived_sites = uniques["Derived"] = {}
    for site, result in candidates(rows, sites_forward.Closure()):
        k = key(site)
        if not result:
            continue
        level, header, proof, deps = result
        if k in selected and RANKS.index(selected[k][0]) <= RANKS.index(level):
            continue
        calls.require(header.endswith(" : " + site["goal"]), k)
        if header not in derived_sites:
            name = f"derived_{len(derived_sites) + 1:04d}"
            derived_sites[header] = name, proof
        selected[k] = level, derived_sites[header][0], deps
    # A stronger proof can replace the last use of a weaker one.
    active = {name for _, name, _ in selected.values()}
    for level, terms in uniques.items():
        uniques[level] = {k: v for k, v in terms.items() if v[0] in active}
    return rows, selected, uniques


def patterns(rows):
    """Invert each input pattern at a tagged node, without claiming a Safe proof.

    In particular a failed helper and a fault-shaped input can have equal
    representations, so clean arguments do not follow from bare equality.
    """
    routes = {(op["symbol"], op["arity"]): i
              for i, op in enumerate(calls.table("operations.csv")) if op["route"] == "node"}
    binders = {rule[0]: rule[1] for _, rule, _ in calls.constructors(Path("JTyped.lean"))}
    selected, declarations = [], {}
    for site in rows:
        if site["role"] != "conclusion" or site["slot"] != "input" or "." in site["path"]:
            continue
        calls.require(site["origin"] == "explicit" and site["goal"].startswith("Safe "), key(site))
        expr = site["goal"].removeprefix("Safe ")
        symbol = json.dumps(site["symbol"], ensure_ascii=False)
        arity = int(site["arity"])
        head, *args = calls.term(expr)
        calls.require(head == "@F." + site["function"] and len(args) >= arity, key(site))
        terms = [calls.show(t) + ".val" for t in args[-arity:]] if arity else []
        xs = "[" + ", ".join(terms) + "]" if terms else "([] : List T)"
        route = routes[site["symbol"], site["arity"]]
        needed = variable_names(expr)
        variables = "".join(" " + calls.show(b) for b in binders[site["constructor"]]
                            if b[0] in needed and b[0] != "α")
        if "α" in needed or "α" in variables:
            variables = " (α : Ty)" + variables
        claim = (f"{expr}.val = .node tag ys ↔ {symbol} = tag ∧ "
                 f"{xs} = ys ∧ {xs}.all T.ok = true")
        statement = variables + " (tag : String) (ys : List T) : " + claim
        if statement not in declarations:
            proof = f"node_iff (k := {symbol}) (xs := {xs}) r{route} tag ys"
            declarations[statement] = f"pattern_{len(declarations) + 1:04d}", proof
        selected.append((site, declarations[statement][0], claim))
    return selected, declarations


def pattern_table(selected, positions):
    result = []
    for site, name, claim in selected:
        module, line = positions[name]
        row = {k: site[k] for k in (*calls.KEY, "slot", "function", "symbol")}
        row.update(goal=claim, module=module, lean_line=str(line),
                   proof=NS + "." + name, status="inversion")
        result.append(row)
    return result


def modules(uniques):
    """Emit ordinary Lean declarations with kernel-checkable proof terms."""
    sources, names, positions = {}, {}, {}
    base = Path(BASE + ".lean").read_text()
    support = re.findall(r"^theorem ([\w.]+)\b", base, re.M)
    names[BASE + "Audit"] = [NS + "." + n for n in support]
    sources[BASE + "Audit"] = ["import " + BASE]
    invariant = "JsProof.JSCert.Typed.SiteModel"
    sources["JSiteRepAudit"] = ["import JSiteForms"]
    names["JSiteRepAudit"] = []
    for name, ns in (("JSiteRep", invariant), ("JSiteProject", NS), ("JSiteForms", NS)):
        src = Path(name + ".lean").read_text()
        names["JSiteRepAudit"].extend(ns + "." + n for n in re.findall(r"^theorem ([\w.]+)\b", src, re.M))
    sources["JSiteLinkAudit"] = ["import JSiteLink"]
    names["JSiteLinkAudit"] = [invariant + "." + n for n in re.findall(
        r"^theorem ([\w.]+)\b", Path("JSiteLink.lean").read_text(), re.M)]
    store = {r["theorem"] for r in calls.table("totality.csv") if r["module"] == "JProofStore"}
    delayed = []
    for level in (*LEVELS, "Derived", "Pattern"):
        base_name = "JSite" + level
        audit = base_name + "Audit"
        names[audit] = []
        ordinary = []
        for statement, (name, proof) in uniques[level].items():
            names[audit].append(NS + "." + name)
            entry = name, statement, proof
            used = set(re.findall(r"@(total_[\w']+)", proof))
            if level not in ("Representation", "Derived") and not used.isdisjoint(store):
                delayed.append(entry)
            else:
                ordinary.append(entry)
        for offset in range(0, len(ordinary), CHUNK):
            title = base_name
            # Retain the original first module as the derived family grows.
            if (len(ordinary) > CHUNK and (offset or level != "Derived")) or level == "Pattern":
                title += f"{offset // CHUNK:02d}"
            imports = ["import JSitePattern"] if level == "Pattern" else [
                "import " + BASE, "import JProofSyntaxOps"]
            if level == "Representation":
                imports = ["import JSiteForms", "import JProofSyntaxOps", "import JProofStore"]
            if level == "Derived":
                imports = ["import JSiteBranch", "import JSiteReturned", "import JSiteFollow", "import JSiteWitness"]
            sources[title] = [*imports, "", *HEADER]
            for name, statement, proof in ordinary[offset:offset + CHUNK]:
                positions[name] = title, len(sources[title]) + 1
                sources[title] += ["theorem " + name + statement + " :=", "  " + proof]
            sources[title].append("end " + NS)
    if delayed:
        title = "JSiteStore"
        sources[title] = ["import " + BASE, "import JProofSyntaxOps", "import JProofStore", "", *HEADER]
        for name, statement, proof in delayed:
            positions[name] = title, len(sources[title]) + 1
            sources[title] += ["theorem " + name + statement + " :=", "  " + proof]
        sources[title].append("end " + NS)
    # Do not send an empty audit to the axiom checker. When the
    # representation cases are all subsumed by stronger certificates
    # the CSV below still records their (empty) remainder.
    if not names["JSiteRepresentationAudit"]:
        del names["JSiteRepresentationAudit"]
    for audit, qualified in names.items():
        if audit not in sources:
            sources[audit] = ["import " + title for title in sorted({
                positions[n.removeprefix(NS + ".")][0] for n in qualified
            })]
        if audit == "JSiteDerivedAudit":
            for unit in ("JSiteClosure", "JSiteTypedApply", "JSiteConvert", "JSiteReturned", "JSiteBranch", "JSiteFollow"):
                source = Path(unit + ".lean").read_text()
                qualified.extend(NS + "." + n for n in re.findall(r"^theorem ([\w.]+)\b", source, re.M))
            for unit in TYPED_UNITS:
                source = Path(unit + ".lean").read_text()
                qualified.extend("JsProof.JSCert.Typed.Stored." + n
                                 for n in re.findall(r"^theorem ([\w.]+)\b", source, re.M))
        if audit == "JSitePatternAudit":
            source = Path("JSitePattern.lean").read_text()
            qualified.extend(NS + "." + n for n in re.findall(r"^theorem ([\w.]+)\b", source, re.M))
        sources[audit] += ["#print axioms " + n for n in qualified]
    files = {name + ".lean": "\n".join(lines) + "\n" for name, lines in sources.items()}
    return files, positions, names


CALL_COLUMNS = (*calls.KEY, "slot", "function", "symbol", "domain", "goal")
PROVED_COLUMNS = (*CALL_COLUMNS, "basis", "assumptions", "module", "lean_line", "proof", "status")


def empty_index(name):
    """An empty tier has a stable schema and cannot hide surplus rows."""
    calls.require(Path(name).name == "sites-representation.csv", f"unexpected empty ledger: {name}")
    return (",".join(PROVED_COLUMNS) + "\n").encode("ascii")


def compare_index(name, rows):
    if rows:
        calls.compare(name, rows)
    else:
        calls.require(empty_index(name) == Path(name).read_bytes(), f"{name}: expected header only")


def tables(rows, selected, positions):
    local, conditional, remaining, represented = [], [], [], []
    entry = []
    per_rule = defaultdict(Counter)
    for site in rows:
        tally = per_rule[site["constructor"]]
        tally["count"] += 1
        if site["proof"]:
            tally["Original"] += 1
            continue
        k = key(site)
        row = {item: site[item] for item in CALL_COLUMNS}
        if k not in selected:
            tally["Open"] += 1
            remaining.append({**row, "status": "open"})
            continue
        level, name, deps = selected[k]
        tally[level] += 1
        module, line = positions[name]
        extra = level in ("Input", "Child", "Representation", "Entry")
        row.update(basis=level, assumptions=";".join(deps), module=module, lean_line=str(line),
                   proof=NS + "." + name, status="conditional" if extra else "proved")
        (entry if level == "Entry" else represented if level == "Representation" else conditional if extra else local).append(row)
    breakdown = []
    for name, counts in per_rule.items():
        cols = {t.lower(): str(counts[t]) for t in ("count", "Original", *LEVELS, "Entry", "Open")}
        calls.require(sum(counts[t] for t in ("Original", *LEVELS, "Entry", "Open")) == counts["count"], name)
        breakdown.append(dict(constructor=name, **cols))
    calls.require(len(breakdown) == 938, "incomplete rule summary")
    indexes = dict(zip(CSV_FILES, (local, conditional, remaining, breakdown), strict=True))
    indexes["sites-representation.csv"] = represented
    indexes["sites-entry.csv"] = entry
    return indexes


def artifacts():
    rows, selected, uniques = compile_sites()
    matches, uniques["Pattern"] = patterns(rows)
    sources, positions, audits = modules(uniques)
    witness = sites_witness.generate()
    sources = {sites_witness.MODULE + ".lean": witness, **sources}
    domain_sources = sites_domains.build()
    sources.update(domain_sources)
    kernel = [*domain_sources.values(), Path("JSiteNode.lean").read_text(), Path("JSiteEntry.lean").read_text()]
    extra = [sites_domains.NS + "." + n for module in kernel
             for n in re.findall(r"^theorem ([\w.]+)\b", module, re.M)]
    calls.require(len(extra) == len(set(extra)), "duplicate input theorem")
    audits["JSiteEntryAudit"] = extra
    sources["JSiteEntryAudit.lean"] = "import JSiteEntry\n" + "".join("#print axioms " + n + "\n" for n in extra)
    additions, names = sites_abort.build(rows, selected, positions, NS)
    audits[sites_abort.AUDIT] = names
    indexes = tables(rows, selected, positions)
    indexes["sites-patterns.csv"] = pattern_table(matches, positions)
    entries = calls.table("totality.csv")
    ops = calls.signatures(entries)
    generated, bindings, names = sites_bindings.build(
        rows, ops, calls.coercions(ops), {r["function"]: r for r in entries}, TermMap, Solver, variable_names)
    sources[sites_bindings.MODULE + ".lean"] = generated
    indexes["sites-bindings.csv"] = bindings
    audits["JSiteBindingAudit"] = names
    sources["JSiteBindingAudit.lean"] = "import " + sites_bindings.MODULE + "\n" + "".join(
        "#print axioms " + n + "\n" for n in names)
    append_audits(SIDE_UNITS, sources, audits)
    checks, ledgers, tests = sites_guards.build(
        rows, ops, calls.coercions(ops), {r["function"]: r for r in entries},
        TermMap, Solver, variable_names, indexes["sites-open.csv"])
    sources.update(checks)
    indexes.update(ledgers)
    audits.update(tests)
    repaired, guarded, names = sites_repair.build(indexes["sites-open.csv"], NS)
    indexes["sites-repairs.csv"] = guarded
    audits[sites_repair.AUDIT] = names
    failed, rejected, names = sites_rejected.build(indexes, ops, calls.coercions(ops), TermMap, variable_names)
    sources.update(failed)
    indexes[sites_rejected.TABLE] = rejected
    audits[sites_rejected.AUDIT] = names
    matches, branches, tests = sites_matching.build(indexes, ops, calls.coercions(ops),
                                                      TermMap, Composition, variable_names)
    sources.update(matches)
    indexes.update(branches)
    audits[sites_matching.AUDIT] = tests
    sources.update(additions)
    dispatch, names = sites_dispatch.build()
    sources.update(dispatch)
    control, witness_names = sites_witness.audit(witness)
    sources[sites_witness.AUDIT + ".lean"] = control
    audits[sites_witness.AUDIT] = witness_names
    sources.update(repaired)
    audits[sites_dispatch.AUDIT] = names
    public, checks = sites_composition.build()
    sources.update(public)
    audits.update(checks)
    live, ledger, names = sites_execution.build(indexes, sources, candidates, RANKS, CALL_COLUMNS, NS)
    sources.update(live)
    indexes[sites_execution.TABLE] = ledger
    audits[sites_execution.AUDIT] = names
    transfers, index, names = sites_visible.build(sys.modules[__name__])
    sources.update(transfers)
    indexes[sites_visible.TABLE] = index
    audits[sites_visible.AUDIT] = names
    arguments, domains, names = sites_arguments.build(sys.modules[__name__], ledger, rejected)
    sources.update(arguments)
    indexes[sites_arguments.TABLE] = domains
    audits[sites_arguments.AUDIT] = names
    append_audits(DOMAIN_UNITS, sources, audits)
    preserved, plain, names = sites_plain.build(sys.modules[__name__])
    sources.update(preserved)
    indexes[sites_plain.TABLE] = plain
    audits[sites_plain.AUDIT] = names
    stores, reached, names = sites_reach.build(sys.modules[__name__])
    sources.update(stores)
    indexes[sites_reach.TABLE] = reached
    audits[sites_reach.AUDIT] = names
    for selection in (sites_projection.references, sites_projection.members, sites_projection.create):
        views, select_audit, names = selection()
        sources.update(views)
        audits[select_audit] = names
    dispatch, _, names = sites_prealloc.build()
    sources.update(dispatch)
    audits[sites_prealloc.AUDIT] = names
    append_audits(DATA_UNITS, sources, audits)
    edits, conditional, names = sites_edits.build(sys.modules[__name__], ledger)
    sources.update(edits)
    indexes[sites_edits.TABLE] = conditional
    audits[sites_edits.AUDIT] = names
    return sources, indexes, audits


def check(audit=None):
    """Reconstruct every proof and its assumptions, then check per-tier audit logs."""
    sources, indexes, audits = artifacts()
    for name, source in sources.items():
        calls.require(Path(name).read_text() == source, f"stale proof source {name}")
    for name, rows in indexes.items():
        compare_index(name, rows)
    if audit is not None:
        for module, names in audits.items():
            actual = audit(module + ".log")
            calls.require(Counter(actual) == Counter(names), f"{module}: nonmatching theorem names")
    return indexes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("generate", "modules"), nargs="?", default="generate")
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    if opts.check:
        indexes = check()
    else:
        sources, indexes, _ = artifacts()
        if opts.command == "modules":
            print(BASE)
            print("JSitePattern")
            print("JSiteRep")
            print("JSiteProject")
            print("JSiteForms")
            print("JSiteLink")
            print("JSiteClosure")
            for unit in TYPED_UNITS:
                print(unit)
            print("JSiteTypedApply")
            print("JSiteConvert")
            print("JSiteReturned")
            print("JSiteBranch")
            print("JSiteFollow")
            for name in sources:
                if name == "JSitePreallocSlots.lean":
                    print("JSitePreallocSlots")
                    print("JSitePreallocFacts")
                    continue
                if name == sites_arguments.BASE + "00.lean":
                    print(sites_arguments.BASE)
                if name == sites_plain.BASE + "Ops.lean":
                    for unit in sites_plain.BEFORE:
                        print(unit)
                if name == sites_plain.BASE + "00.lean":
                    for unit in sites_plain.SUPPORT:
                        print(unit)
                if name == sites_reach.BASE + "Buckets.lean":
                    for unit in sites_reach.MANUAL:
                        print(unit)
                if name == sites_reach.AUDIT + ".lean":
                    for unit in sites_reach.AFTER:
                        print(unit)
                if name == sites_plain.AUDIT + ".lean":
                    print(sites_plain.TREE)
                if name == sites_visible.BASE + "00.lean":
                    print(sites_visible.BASE)
                if name == sites_visible.AUDIT + ".lean":
                    print(sites_visible.TREE)
                if name == sites_witness.MODULE + ".lean":
                    for unit in sites_witness.UNITS:
                        print(unit)
                if name == sites_witness.AUDIT + ".lean":
                    print(sites_witness.MODULE + "Counter")
                if name == sites_matching.MODULE + ".lean":
                    print(sites_matching.BASE)
                if name == sites_rejected.MODULE + ".lean":
                    print(sites_rejected.BASE)
                if name == sites_abort.MODULE + ".lean":
                    for unit in sites_abort.UNITS:
                        print(unit)
                if name == sites_composition.INTRO + ".lean":
                    for unit in sites_composition.BEFORE:
                        print(unit)
                if name == sites_composition.COMPOSE + ".lean":
                    for unit in sites_composition.AFTER:
                        print(unit)
                if name == sites_repair.MODULE + ".lean":
                    print("JSiteParser")
                if name == sites_dispatch.AUDIT + ".lean":
                    for unit in sites_dispatch.UNITS:
                        print(unit)
                if name == sites_bindings.MODULE + ".lean":
                    for unit in sites_bindings.UNITS:
                        print(unit)
                if name == sites_guards.NEGATIVE + ".lean":
                    for unit in sites_guards.UNITS:
                        print(unit)
                if extra := (SIDE_UNITS | DOMAIN_UNITS | DATA_UNITS).get(name.removesuffix(".lean")):
                    for unit in extra[1]:
                        print(unit)
                if name == "JSiteEntryAudit.lean":
                    print("JSiteNode")
                    print("JSiteEntry")
                print(name.removesuffix(".lean"))
            return
        for name, source in sources.items():
            Path(name).write_text(source)
        for name, rows in indexes.items():
            if rows:
                calls.save(name, rows)
            else:
                Path(name).write_bytes(empty_index(name))
    for name, rows in indexes.items():
        print(name, len(rows), Counter(r.get("basis") for r in rows if "basis" in r))


if __name__ == "__main__":
    main()
