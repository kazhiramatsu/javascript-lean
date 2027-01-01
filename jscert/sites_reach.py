"""A lower bound on every state inspected along a revised derivation.

Analyze the actual input slots. Their Lean equations tie the table back
to the concrete dispatcher and the unmodified abort selector. Root
coverage intentionally differs from adjacent-child monotonicity.
"""
from collections import defaultdict
from pathlib import Path
import re

import calls
import sites_forward
import sites_rep
import sites_visible
from sites_plain import combine, val

NS = "JsProof.JSCert.Typed.Reach"
BASE = "JSiteReach"
TABLE = "sites-reach.csv"
SLOTS = BASE + "Slots"
WIDTH = 2
BUCKETS = 19


def header(imports, extra=""):
    return [*("import " + v for v in imports), "", f"namespace {NS}", "open Concrete Total" + extra,
            "set_option maxRecDepth 18000", "set_option maxHeartbeats 125000",
            "set_option backward.match.sparseCases false", "set_option Elab.async false", ""]


def positions():
    rows = re.findall(r'\("([^"]+)", (\d+), (true|false)\)', Path("JOut.lean").read_text())
    plans = {k:(int(i), b) for k, i, b in rows}
    calls.require(len(plans) == len(rows) == 303, "expected 303 unique abort selectors")
    return plans


def nest(r):
    return [i for i, t in enumerate(r["arguments"].split(";")) if t == ".t_ext_expr"]


def key(r):
    return r["symbol"], int(r["arity"])


def control(t):
    return t in {".t_ext_expr", ".t_ext_stat", ".t_ext_prog", ".t_expr", ".t_stat", ".t_prog"} or t.startswith("(.request ")


def bucket(key):
    return len(key.encode("utf-8")) % BUCKETS


def bucket_unit():
    # Keep the JOut order within every group. Exposure of these lists
    # is justified by kernel equalities to a filter over all 303 slots.
    rows = [[] for _ in range(BUCKETS)]
    for k, (i, b) in positions().items():
        rows[bucket(k)].append(f'("{k}",{i},{b})')
    lines = header([BASE + "Bucket"])
    for i, table in enumerate(rows):
        values = ",\n  ".join(table)
        lines.extend([f"def rows{i} : List Row := [\n  {values}]",
                      f"theorem bucket{i} : narrowed {i} = rows{i} := by decide +kernel", ""])
    return "\n".join([*lines, f"end {NS}", ""])


def markers():
    plans = positions()
    routes = {key(r): i for i, r in enumerate(calls.table("operations.csv"))}
    result = {}
    for r in calls.table("totality.csv"):
        if r["route"] != "node" or not control(r["result"]):
            continue
        k = r["symbol"]
        slot = "none"
        if k in plans:
            i, b = plans[k]
            slot = f'(some ("{k}",{i},{b}))'
        ns = str(nest(r))
        n = routes[key(r)]
        line = (f'theorem marker{n} : Index "{k}" {slot} {ns} := '
                f'indexed bucket{bucket(k)} (by decide +kernel)')
        calls.require(n not in result or result[n] == line, f"overloaded control slot {key(r)}")
        result[n] = line
    return result


def slot_units(used):
    entries = [line for idx, line in markers().items() if idx in used]
    calls.require(len(entries) == len(used), "missing marker")
    for i in range(0, len(entries), 100):
        name = SLOTS + str(i // 100)
        yield name, "\n".join([*header([BASE + "Buckets"]), *entries[i:i + 100], f"end {NS}", ""])


WRAPS = {"out_ter_2": "outState", "out_void_1": "outVoid", "specret_val_2": "specret",
         "ret_2": "returned", "vret_2": "value", "dret_2": "descriptor"}
WRITES = {"object_write_3": "objectWrite", "env_record_write_3": "environmentWrite",
          "env_record_write_decl_env_5": "declarationWrite"}
ALLOC = {"object_alloc_2": "alloc", "lexical_env_alloc_decl_2": "declarative",
         "lexical_env_alloc_object_4": "objectRecord", "sym42": "paired"}
UPDATES = {"object_set_property_5": ("write", 0), "object_rem_property_4": ("erase", 0),
           "object_heap_set_extensible_4": ("extensible", 1)}
INTRO = {"spec_identifier_resolution_2": "identifier", "spec_to_primitive_auto_1": "auto",
         "alt0": "alt0", "alt1": "alt1"}
ORIGINAL = {".t_expr": "expression", ".t_stat": "statement", ".t_prog": "program"}


def args(x):
    return " ".join(y.text for y in x.children)


def raw(x):
    return "[" + ",".join(map(val, x.children)) + "]"


def sub_ok(x, symbol, i, ok):
    h = f'(Site.inputs "{symbol}" {raw(x)} {ok})'
    for _ in range(i):
        h = f"(Site.rest {h})"
    return f"(Site.first {h})"


def drop(x):
    while x.kind == "show":
        x = x.children[0]
    return x


class Plan:
    """Follow a saved state through the actual order of premises.

    State terms are only introduced from the entry, a successful guarded
    update, allocation, or a reached child's answer. Each object write
    must refer back to a proved old-value lookup at the same address.
    """

    def __init__(self, api, name, solver, routes, plans):
        self.api, self.name, self.solver = api, name, solver
        self.routes, self.plans = routes, plans
        self.variables = solver.leaves
        self.memory = {}
        self.reads, self.replacements, self.environments = {}, {}, {}
        self.refs, self.sources, self.lines = {}, [], []
        self.order, self.allowed = [], {"entry", "origin"}
        self.methods = set()

    def record(self, label, typ, proof):
        self.lines.append((label, f"    have {label} : {typ} := {proof}"))
        self.refs[label] = proof
        return label

    def bind(self, x, kind, proof, step):
        token = x.text
        if token not in self.memory:
            self.methods.add(step)
            self.memory[token] = self.record(f"z{len(self.lines)}", f"{kind} base {val(x)}", proof)
        return self.memory[token]

    def dependencies(self, t):
        # A child has already been checked for representation under
        # NoSymbols. Track entry checks pN.1 separately from any use of
        # this child's answer, including the weaker clean-output pN.2.1.
        t = re.sub(r"\bp(\d+)\.1\b", r"before\1", t)
        t = re.sub(r"\bp(\d+)\.2\.1\b", r"clean\1", t)
        deps = set()
        for part in re.findall(r"\b(?:[idzh]\d+|g(?:extra)?\d+|entry|origin|result|prior|(?:p|before|clean)\d+)\b", t):
            if part.startswith("d") and part[1:].isdigit():
                deps.add(part)
            elif part in self.refs:
                deps.update(self.dependencies(self.refs[part]))
            else:
                deps.add(part)
        return deps

    def trace(self, k, t):
        deps = self.dependencies(t)
        calls.require(deps <= self.allowed, f"{self.name} {k}: late {deps-self.allowed}")
        self.sources.append(f"{k}=" + "+".join(sorted(deps)))

    def route(self, x):
        r = self.solver.totals[x.fn]
        return r, self.routes[key(r)]

    def marker(self, x, ok, rule="node"):
        r, n = self.route(x)
        calls.require(r["route"] == "node", f"{self.name}: missing node {x.text}")
        return f'({rule} (k:="{r["symbol"]}") (xs:={raw(x)}) r{n} marker{n} {ok})'

    def offer(self, x, h, ok):
        """Project selected normal and abrupt outcomes, including nested controls."""
        x = drop(x)
        if x.text in self.memory:
            return
        if not x.fn:
            self.memory[x.text] = h
            return
        if x.fn in WRAPS:
            s = x.children[0]
            self.bind(s, "Retains", f"(Reach.{WRAPS[x.fn]} {args(x)} {ok}).mp {h}", x.fn)
            return
        r, _ = self.route(x)
        slot = self.plans.get(r["symbol"])
        if not slot and not nest(r):
            return
        if h == "origin.2":
            projected = f"({self.marker(x, ok, 'readNode')} {h})"
        else:
            projected = f"({self.marker(x, ok)}.mp {h})"
        if slot:
            i = slot[0]
            ok_child = sub_ok(x, r["symbol"], i, ok)
            self.offer(x.children[i], f"(availableSlot {projected}.1 {ok_child})", ok_child)
        for j, i in enumerate(nest(r), 1):
            self.offer(x.children[i], projected + ".2"*j + ".1", sub_ok(x, r["symbol"], i, ok))

    def known(self, x):
        calls.require(x.text in self.memory, f"{self.name}: missing state or saved reply {x.text} / {list(self.memory)[:10]}")
        return self.memory[x.text]

    def clean(self, x):
        fact = self.solver.known.get(x.text)
        calls.require(fact is not None, f"{self.name}: unknown representation {x.text}")
        return fact.proof

    def state(self, x, ok=None):
        if not x.fn:
            return self.known(x)
        if x.fn == "state_initial_0":
            return "(start origin)"
        calls.require(x.fn in WRITES, f"{self.name}: unknown update {x.text}")
        self.methods.add(x.fn)
        extra = ""
        if x.fn == "object_write_3":
            s, l, o = x.children
            calls.require((s.text, l.text, o.text) in self.replacements, f"unjustified object update {x.text}")
            extra = " " + self.replacements[s.text, l.text, o.text]
        return f"({WRITES[x.fn]} {args(x)}{extra} {ok or self.clean(x)} {self.known(x.children[0])})"

    def produce(self, x, ok):
        if not x.fn:
            return self.known(x)
        calls.require(x.fn in WRAPS, f"{self.name}: unknown result {x.text}")
        self.methods.add(x.fn)
        s = x.children[0]
        code = self.state(s, sub_ok(x, self.route(x)[0]["symbol"], 0, ok))
        return f"((Reach.{WRAPS[x.fn]} {args(x)} {ok}).mpr {code})"

    def admitted(self, s, x, ok):
        expr = drop(x)
        if expr.fn == "spec_env_record_delete_binding_1_3":
            l, k, e = expr.children
            read = self.environments.get((s.text, l.text, e.text))
            calls.require(read is not None, f"{self.name}: missing environment lookup")
            self.methods.add("env_record_binds_3")
            return f"(admittedDelete {k.text} {read} {ok})"
        return f"(.inl {self.current(x, ok)})"

    def current(self, x, ok):
        x = drop(x)
        if x.kind == "choose":
            # The chosen control may be used only if both branches are covered.
            p, a, b = x.children
            left = self.current(a, None)
            right = self.current(b, None)
            return f"(chooseControl {p.text} {a.text} {b.text} {left} {right})"
        if self.variables.get(x.text) in ORIGINAL or x.fn == "funcbody_prog_1":
            ty = self.variables.get(x.text, ".t_prog")
            return f"({ORIGINAL[ty]} {x.text} {ok})"
        if not x.fn:
            return self.known(x)
        if x.fn in INTRO:
            return f"(Reach.{INTRO[x.fn]} {args(x)} {ok})"
        r, _ = self.route(x)
        k = r["symbol"]
        if k not in self.plans and not nest(r):
            n = self.route(x)[1]
            return f'(neutral (k:="{k}") (xs:={raw(x)}) r{n} marker{n})'
        calls.require(ok is not None, f"{self.name}: conditional with saved store")
        direct = "trivial"
        if slot := self.plans.get(k):
            i = slot[0]
            direct = "fun _ => " + self.produce(x.children[i], sub_ok(x, k, i, ok))
        nested = [self.current(x.children[i], sub_ok(x, k, i, ok)) for i in nest(r)]
        return f"({self.marker(x,ok)}.mpr {combine([direct,*nested,'trivial'])})"

    def issued(self, x):
        if x.kind == "choose":
            _, a, b = x.children
            return f"(Reach.optional {args(x)} {self.issued(a)} {self.issued(b)})"
        calls.require(x.fn in ALLOC, f"{self.name}: unknown allocation {x.text}")
        self.methods.add(x.fn)
        s = x.children[1 if x.fn == "sym42" else 0]
        return f"(Reach.{ALLOC[x.fn]} {args(x)} {self.known(s)})"

    def replace(self, a, b, h):
        mode = {"object_set_proto_2": "prototype", "object_with_extension_2": "extension",
              "object_for_args_object_6": "arguments"}.get(b.fn)
        if not mode or not b.children or b.children[0].text not in self.reads:
            return
        s, l, read = self.reads[b.children[0].text]
        self.replacements[s, l, a.text] = f"(replaced {read} {h} (Reach.{mode} {args(b)}))"

    def accept(self, x, h):
        if x.kind == "∧":
            for j, y in enumerate(x.children, 1):
                self.accept(y, h + f".{j}")
        elif x.kind == "holds":
            test = x.children[0]
            if test.fn == "object_binds_3":
                s, l, old = test.children
                self.reads[old.text] = (s.text, l.text, h)
            if test.fn == "env_record_binds_3":
                s, l, record = test.children
                self.environments[s.text, l.text, record.text] = h
            if update := UPDATES.get(test.fn):
                method, i = update
                proof = f"Reach.{method} {args(test)} {h} {self.known(test.children[i])}"
                self.bind(test.children[-1], "Retains", proof, test.fn)
        elif x.kind == "=":
            a, b = x.children
            if self.variables.get(a.text) == ".t_object":
                self.replace(a, b, h)
            elif self.variables.get(a.text) == ".t_state":
                self.bind(a, "Retains", f"move {h} {self.state(b)}", "equation")
            elif self.variables.get(a.text) == ".t_ext_expr":
                self.bind(a, "Control", f"equalControl {h} {self.current(b,None)}", "controlChoice")
            elif a.fn == "sym42" and self.variables.get(a.children[-1].text) == ".t_state":
                proof = f"unpack {args(a)} {b.text} {h} {self.clean(a)} {self.issued(b)}"
                self.bind(a.children[-1], "Retains", proof, "allocation")
        elif self.name == "red_spec_env_record_delete_binding_1_decl_indom" and h == "g2":
            t = self.api.Expr("v7", [])
            s = self.api.Expr("v2", [])
            live = "(deleteBound v2 v4 v5 v6 i3 origin.1 origin.2)"
            proof = f"branch v7 v2 v4 v6 v5 v0 v8 {live} {self.clean(t)} {h} {self.known(s)}"
            self.bind(t, "Retains", proof, "conditional")

    def abort(self):
        form = self.name.split("_")[1]
        var = "v4" if form == "spec" else "v3"
        picked = f"(OutSelection.{form} v2 {var} g1).2"
        h = f"(fromAbort origin.2 {picked}.1 {picked}.2)"
        return f"abnormalReply α {var} {h}" if form == "spec" else h


def prove(api, solver, terms, routes, plans, rule, arguments, reference):
    name, binders, guards, _, children = arguments
    calls.require(name == rule["constructor"], "different rule order")
    schedule = list(calls.schedule(rule, arguments, reference[name]))
    goal = terms.start(*schedule[-1])
    solver.start(goal)
    plan = Plan(api, name, solver, routes, plans)
    for j, x in enumerate(goal.children[:-1], 1):
        way = "" if len(goal.children) == 2 else [".1", ".2.1", ".2.2"][j - 1]
        plan.record(f"i{j}", f"{val(x)}.ok = true", "entry" + way)
    if len(goal.children) == 4:
        state, _, control, _ = goal.children
        plan.offer(state, "origin.1", "i1")
        plan.offer(control, "origin.2", "i3")
    earlier, guards_used = [], []
    for i, role, tree in schedule[:-1]:
        x = terms.start(i, role, tree)
        solver.add(x)
        solver.close()
        if role == "child":
            # pN.1 is the independent input representation theorem, dN
            # the new store theorem granted only after that child's entry.
            s, _, e, out = x.children
            select = "later" if earlier else "firstChild"
            post = plan.record(f"p{i}", "Post base " + x.text, f"{select} prior")
            plan.allowed.add(f"before{i}")
            req = combine([plan.state(s), plan.admitted(s, e, f"{post}.1.2.2")])
            plan.trace(f"input{i}", req)
            ready = plan.record(f"h{i}", "Entry base " + x.text, req)
            answered = plan.record(f"d{i}", "Return base " + x.text, f"{post}.2.2 {ready}")
            solver.offer(out, api.Fact(f"{post}.2.1", frozenset({answered})))
            plan.offer(out, answered, f"{post}.2.1")
            plan.order.append(answered)
            plan.allowed.update({answered, f"clean{i}"})
            earlier.append(i)
        else:
            calls.require(role == "guard", f"{name}: {role}")
            h = f"g{i}"
            guards_used.append(h)
            plan.order.append(h)
            plan.allowed.add(h)
            solver.accept(i, role, x)
            solver.close()
            plan.accept(x, h)
    calls.require(len(earlier) == len(children) and len(guards_used) == len(guards), f"{name}: arity")
    plan.allowed.add("result")
    if name in sites_visible.EXTENSIONS:
        kind = "disabled"
        answer = "False.elim (Visible.disabled v2 g1)"
        plan.trace(kind, answer)
    else:
        if name in {"red_prog_abort", "red_expr_abort", "red_stat_abort", "red_spec_abort"}:
            kind = "abort"
            final = plan.abort()
        else:
            out = goal.children[-1]
            kind = "forward" if not out.fn else "return"
            final = plan.produce(out, "result")
        plan.trace("answer", final)
        more = ["noMore", "oneMore", "twoMore"][len(earlier)] + "".join(f" h{i}" for i in earlier)
        answer = combine([final, more])
    used = [f"    exact {answer}"]
    for label, line in reversed(plan.lines):
        if re.search(rf"\b{label}\b", "\n".join(used)):
            used.append(line)
    text = "\n".join(used)
    names = set(re.findall(r"\b(?:v\d+|α|g(?:extra)?\d+|origin|entry|prior|result)\b", text))
    parameters = [*(b[0] for b in binders), *guards_used, "entry", "result", "origin", "prior"]
    head = "  (fun " + " ".join(k if k in names else "_" + k for k in parameters) + " => by"
    lines = [head, *reversed(used)]
    lines[-1] += ")"
    marks = {int(v) for v in re.findall(r"\bmarker(\d+)\b", text)}
    row = dict(source_order=rule["premise_order"], revised_order=";".join(plan.order), kind=kind,
             inputs=str(len(earlier)), sources=";".join(plan.sources), steps=";".join(sorted(plan.methods)))
    return lines, row, marks


def blocks(api, revised=Path("JExecution.lean")):
    entries = calls.table("totality.csv")
    ops = calls.signatures(entries)
    edges = calls.coercions(ops)
    totals = {r["function"]:r for r in entries}
    projection = sites_rep.Projection(ops)
    source = calls.constructors(revised)
    reference = {a[0]:a[2] for _, a, _ in calls.constructors(Path("JTyped.lean"))}
    closure = sites_forward.Closure()
    plans = positions()
    routes = {key(r): i for i, r in enumerate(calls.table("operations.csv"))}
    for rule, (family, arguments, _) in zip(calls.table("rules.csv"), source, strict=True):
        terms = api.TermMap(ops, edges, calls.bind({}, arguments[1]), calls.EXECUTION_PREDICATES)
        solver = api.Composition(totals, projection, closure, terms.env)
        solver.execution = True
        block, row, marks = prove(api, solver, terms, routes, plans, rule, arguments, reference)
        yield family, rule, block, row, marks


AUDIT = BASE + "Audit"
RULES = BASE + "Rules"
TREE = BASE + "Tree"
MANUAL = [BASE + suffix for suffix in ("Maps", "Supply", "Cell", "", "Delta", "Update", "Write", "Alloc", "Post", "Control",
                                        "Source", "Apply", "Transfer", "Entry", "Bucket")]


def statement(name, target):
    elim = " by\n  cases step with" if target == "Applies" else (
        f"\n  Execution.{target}.rec (motive := fun g xs _ => Transfer base g xs)")
    return [f"theorem {name} {{cfg : Input}} {{g : Judgment}} {{xs : List Judgment}}",
            f"    (base : Watch) (step : Execution.{target} cfg g xs) : Transfer base g xs :={elim}"]


def generate(api):
    units, groups, index, marks = {}, defaultdict(list), [], set()
    for family, rule, block, row, used in blocks(api):
        groups[family].extend(block)
        marks.update(used)
        index.append(dict(family=family, constructor=rule["constructor"], **row,
                          proof=f"{NS}.transfer{family}"))
    families = [f"Family{i:02d}" for i in range(40)]
    calls.require(list(groups) == families, "unexpected family order")
    units[BASE + "Buckets.lean"] = bucket_unit()
    slots = []
    for name, text in slot_units(marks):
        slots.append(name)
        units[name + ".lean"] = text
    imports, dispatch = [], []
    for i in range(0, len(families), WIDTH):
        batch = BASE + f"{i:02d}"
        imports.append(batch)
        lines = header([BASE + "Transfer", *slots], " Total.Site Objects Values")
        for family in families[i:i + WIDTH]:
            name = "transfer" + family
            lines += [*statement(name, family), *groups[family], "  step", ""]
            dispatch.append(f"  | use{family} r => exact {name} base r")
        units[f"{batch}.lean"] = "\n".join(lines + [f"end {NS}", ""])
    units[f"{RULES}.lean"] = "\n".join([*header(imports), *statement("transferRule", "Applies"),
                                      *dispatch, "", f"end {NS}", ""])
    return units, index

AFTER = [TREE, BASE + "States", BASE + "Life", BASE + "Watch", BASE + "Branches", BASE + "History"]


def build(api):
    units, rows = generate(api)
    names = []
    for stem in [*MANUAL, *(name.removesuffix(".lean") for name in units), *AFTER]:
        name = stem + ".lean"
        source = units[name] if name in units else Path(name).read_text()
        names.extend(NS + "." + item for item in re.findall(r"^theorem ([\w.]+)\b", source, re.M))
    calls.require(len(set(names)) == len(names), "duplicate store theorem")
    units[AUDIT + ".lean"] = "\n".join(["import " + AFTER[-1], *("#print axioms " + n for n in names), ""])
    return units, rows, names
