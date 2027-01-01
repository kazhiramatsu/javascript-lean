"""Check legacy JRules against JTyped without importing any generator.

The two parsers share a term vocabulary. A typed occurrence gets its symbol
and argument types from the implementation in JFunctions and the separate
Sign declaration in JTypes, never from a suffix on its Lean identifier.
The constraints below check surface type compatibility (including possible
coercions), not Lean's elaborated proof term or semantic equivalence.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

if __package__:
    from .audit_coq import (ALIASES, JUDGMENTS, Lean, Rule, Tree, at,
                            fingerprint, goal, lex, positions)
else:
    from audit_coq import (ALIASES, JUDGMENTS, Lean, Rule, Tree, at,
                           fingerprint, goal, lex, positions)


def ty(tag, *args):
    return Tree(tag, args)


def show(t):
    return t.tag if not t.args else t.tag + "(" + ",".join(map(show, t.args)) + ")"


ARROWS = {"number -> number": "unary", "number -> number -> number": "math",
          "value -> ext_expr": "conv", "value -> ext_spec": "specfn",
          "int -> int -> int": "bits"}


def legacy_type(s):
    if s in ALIASES:
        return legacy_type(ALIASES[s])
    if s.startswith("(") and s.endswith(")"):
        return legacy_type(s[1:-1])
    if s in ARROWS:
        return ty(ARROWS[s])
    if s == "ext_spec":
        return ty("request", ty("α"))
    if s == "T":
        return ty("α")
    if s == "Type":
        return ty("Ty")
    if " * " in s and "(" not in s:
        a, b = s.split(" * ", 1)
        return ty("pair", legacy_type(a), legacy_type(b))
    if " " in s:
        head, arg = s.split(" ", 1)
        return ty({"list": "seq", "specret": "reply", "option": "opt"}[head], legacy_type(arg))
    return ty(s)


@dataclass(frozen=True)
class Signature:
    params: tuple[str, ...]
    args: tuple[Tree, ...]
    result: Tree
    symbol: str
    group: str
    line: int


class Syntax(Lean):
    def expect(self, text):
        for word in text.split():
            self.take(word)

    def params(self):
        if not self.eat("{"):
            return ()
        out = [self.name().text]
        while not self.eat(":"):
            out.append(self.name().text)
        self.expect("Ty }")
        return tuple(out)

    def sort(self):
        if self.eat("("):
            self.take(".")
            name = self.name().text
            args = [self.sort()]
            if name == "pair":
                args.append(self.sort())
            self.take(")")
            return ty(name, *args)
        if self.eat("."):
            name = self.name()
            if name.text.startswith("t_"):
                return ty(name.text[2:])
            raise ValueError(f"line {name.line}: expected atom, got {name.text}")
        t = self.take()
        if t.text not in {"a", "b", "r", "α"}:
            raise ValueError(f"line {t.line}: unexpected type {t.text}")
        return ty(t.text)

    def arguments(self):
        vars = {}
        while self.eat("("):
            name = self.name().text
            if name in vars:
                raise ValueError(f"repeated argument {name}")
            self.expect(": E")
            vars[name] = self.sort()
            self.take(")")
        return vars


def signatures(text):
    p = Syntax(lex(text, False))
    while p.peek() != "inductive" or p.peek(1) != "Sign0":
        p.take()
    entries = {}
    while p.peek(1) != "Signature":
        p.take("inductive")
        group = p.name().text
        p.expect(": String → List Ty → Ty → Prop where")
        while p.eat("|"):
            name = p.name()
            params = p.params()
            p.expect(f": {group}")
            symbol = p.string()
            p.take("[")
            args = []
            if not p.eat("]"):
                args.append(p.sort())
                while p.eat(","):
                    args.append(p.sort())
                p.take("]")
            if name.text in entries:
                raise ValueError(f"JTypes:{name.line} duplicate signature {name.text}")
            entries[name.text] = Signature(params, tuple(args), p.sort(),
                                           symbol.text, group, name.line)
    return entries


def implementations(p, signs):
    while p.peek() != "namespace" or p.peek(1) != "F":
        p.take()
    p.expect("namespace F")
    defs = {}
    while p.eat("def"):
        fn = p.name()
        params = p.params()
        variables = p.arguments()
        p.expect(": E")
        result = p.sort()
        p.expect(": = ⟨ op { }")
        symbol = p.string().text
        p.take("[")
        for i, v in enumerate(variables):
            if i:
                p.take(",")
            p.take(v + ".val")
        p.expect("] , . apply ( .")
        proof = p.name().text
        p.expect(f". {fn.text} )")
        for v in variables:
            p.expect(f"( . cons {v}.property")
        p.expect(". nil")
        for _ in variables:
            p.take(")")
        p.take("⟩")
        if fn.text in defs or fn.text not in signs:
            raise ValueError(f"JFunctions:{fn.line} duplicate/unknown definition {fn.text}")
        sig = signs[fn.text]
        observed = (params, tuple(variables.values()), result, symbol, proof)
        expected = (sig.params, sig.args, sig.result, sig.symbol, "group" + sig.group[4:])
        if observed != expected:
            raise ValueError(f"{fn.text} JFunctions:{fn.line} differs from JTypes:{sig.line}")
        defs[fn.text] = fn.line
    p.expect("end F")
    if defs.keys() != signs.keys():
        raise ValueError("signature/definition inventory mismatch")
    return defs


# The first four coercions keep the underlying term. All others call F.
IDENTITY = {("expr", "ext_expr"): "basicExpr", ("stat", "ext_stat"): "basicStat",
            ("prog", "ext_prog"): "basicProg", ("prealloc", "object_loc"): "builtin"}


def coercions(p, signs):
    edges = defaultdict(set)
    while p.eat("instance"):
        p.expect(": Coe ( E")
        src = p.sort()
        p.expect(") ( E")
        dst = p.sort()
        p.expect(") : = ⟨")
        if (src.tag, dst.tag) in IDENTITY:
            p.expect("fun a = > ⟨ a.val , . " + IDENTITY[src.tag, dst.tag] + " a.property ⟩")
        else:
            name = p.take()
            key = name.text.removeprefix("F.")
            sig = signs.get(key)
            if not name.text.startswith("F.") or not sig or (sig.args, sig.result) != ((src,), dst):
                raise ValueError(f"JFunctions:{name.line} invalid coercion {name.text}")
        p.take("⟩")
        edges[src].add(dst)
    return edges


def judgment_types(p):
    # Check the entry points used by the exceptional rewrites explicitly.
    p.expect('def abnormal ( r : Ty ) ( o : E . t_out ) : E ( . reply r ) : = '
             '⟨ . node "specret_out" [ o.val ] , . abnormal r o.property ⟩')
    p.expect("def holds ( x : E . t_bool ) : Prop : = x.val = yes")
    p.expect("def parses ( cfg : Input ) ( x : E . t_string ) ( b : E . t_bool ) "
             "( p : E . t_prog ) : Prop : = parseEntry cfg x.val b.val = some ( some p.val )")
    p.expect("inductive Judgment where")
    goals = {}
    for tag in JUDGMENTS:
        p.expect("| " + tag)
        if tag == "spec":
            p.expect("{ r : Ty }")
        goals[tag] = list(p.arguments().values())
        actual = list(map(show, goals[tag]))
        expected = (["prog", "out"] if tag == "javascript" else
                    ["state", "execution_ctx", "request(r)", "reply(r)"] if tag == "spec" else
                    ["state", "execution_ctx", "ext_" + tag, "out"])
        if actual != expected:
            raise ValueError(f"Judgment.{tag} has ports {actual}, expected {expected}")
    return goals


class Catalog:
    def __init__(self, types, functions):
        self.sign = signatures(types)
        p = Syntax(lex(functions, False))
        self.lines = implementations(p, self.sign)
        self.edges = coercions(p, self.sign)
        self.goals = judgment_types(p)

    def converts(self, a, b):
        todo, seen = [a], set()
        while todo:
            x = todo.pop()
            if x == b:
                return True
            if x not in seen:
                seen.add(x)
                todo.extend(self.edges.get(x, ()))
        return False


class Typed(Syntax):
    """Read the actual typed syntax and retain its instantiations and ports."""
    def __init__(self, tokens, catalog, legacy):
        super().__init__(tokens)
        self.catalog = catalog
        self.calls, self.types, self.annotations = {}, {}, {}
        self.changes = []
        self.locals = []
        # In the polymorphic rules the original type binder is moved to
        # the front. Keep references indexed by the original slot.
        self.slots = sorted(range(len(legacy.binders)), key=lambda i: legacy.binders[i][1] != "Type")

    def binder(self, local=False):
        self.take("(")
        name = self.take()
        if name.text in self.env or name.text in {"F", "cfg", "holds", "choose"}:
            raise ValueError(f"line {name.line}: shadowed identifier {name.text}")
        self.take(":")
        if self.eat("Ty"):
            if name.text != "α" or local:
                raise ValueError(f"line {name.line}: unexpected type binder")
            kind = ty("Ty")
        else:
            self.take("E")
            kind = self.sort()
        self.take(")")
        if local:
            index = sum(a.tag.startswith("$local") for a in self.env.values())
            ref = at(name, "$local" + str(index))
            self.locals.append((name, ref, kind))
        else:
            if len(self.binders) >= len(self.slots):
                raise ValueError(f"line {name.line}: extra binder {name.text}")
            ref = at(name, "$" + str(self.slots[len(self.binders)]))
            self.binders.append((name, kind))
        self.types[id(ref)] = kind
        self.env[name.text] = ref
        return ref

    def variable(self, token, projection=False):
        name = token.text
        if projection:
            if not name.endswith(".val"):
                raise ValueError(f"line {token.line}: expected a .val projection")
            name = name[:-4]
        if name not in self.env:
            raise ValueError(f"line {token.line}: unknown variable {name}")
        ref = self.env[name]
        x = at(token, ref.tag)
        self.types[id(x)] = self.types[id(ref)]
        return x

    def function(self):
        t = self.take()
        fn = t.text[2:]
        sig = self.catalog.sign.get(fn)
        if not sig or sig.symbol == "parse":
            raise ValueError(f"line {t.line}: unknown function or bypassed cfg: {t.text}")
        if self.peek() == "(" and self.peek(1) == "a":
            self.expect("( a : =")
            explicit = self.sort()
            self.take(")")
            if sig.symbol != "nil" or explicit != ty("value"):
                raise ValueError(f"line {t.line}: unexpected type parameter on {t.text}")
            term = at(t, "op:@nil", at(t, "op:value"))
            self.annotations[id(term)] = explicit
            self.changes.append("@nil value → nil(a:=value)")
        else:
            args = [self.term() for _ in sig.args]
            term = at(t, "op:" + sig.symbol, *args)
        self.calls[id(term)] = fn
        return term

    def term(self):
        if self.peek() != "(":
            return self.variable(self.take())
        start = self.take()
        tag = self.peek()
        if tag.startswith("F."):
            tree = self.function()
        elif self.eat("."):
            k = self.name().text
            tree = goal(start, k, *(self.term() for _ in range(JUDGMENTS.get(k, 0))))
        elif tag in {"¬", "holds"}:
            tree = at(self.take(), tag, self.term())
        elif tag in {"∀", "∃"}:
            self.take()
            old = self.env.copy()
            refs = [self.binder(True)]
            while not self.eat(","):
                refs.append(self.binder(True))
            tree = at(start, tag, *refs, self.term())
            self.env = old
        elif self.eat("choose"):
            kind = None
            if self.peek() == "(" and self.peek(1) == "α":
                self.expect("( α : = E")
                kind = self.sort()
                self.take(")")
            tree = at(start, "choose", self.term(), self.term(), self.term())
            if kind:
                self.annotations[id(tree)] = kind
                self.changes.append("choose:" + show(kind))
        elif self.eat("parses"):
            self.take("cfg")
            test = at(start, "op:parse", self.term(), self.term(), self.term())
            tree = at(start, "holds", test)
            self.changes.append("parse → parses cfg")
        elif self.eat("parseEntry"):
            self.take("cfg")
            args = [self.variable(self.take(), True) for _ in range(2)]
            self.expect("= some none")
            tree = at(start, "parse-miss", *args)
        elif self.eat("show"):
            self.take("E")
            kind = self.sort()
            self.take("from")
            tree = at(start, "op:asType", self.term(), at(start, "op:" + show(kind)))
            self.annotations[id(tree)] = kind
            self.changes.append("asType → show " + show(kind))
        elif self.eat("abnormal"):
            tree = at(start, "op:@specret_out", self.variable(self.take("α")), self.term())
            self.changes.append("@specret_out → abnormal α")
        else:
            left, operator = self.term(), self.take()
            if operator.text not in {"∧", "∨", "=", "≠"}:
                raise ValueError(f"line {operator.line}: bad connective {operator.text}")
            tree = at(operator, operator.text, left, self.term())
        self.take(")")
        return tree

    def rule(self, family):
        while self.peek() == "(":
            self.binder()
        self.take(":")
        guards = []
        while self.peek() == "(":
            guards.append(self.term())
            self.take("→")
        self.expect(family + " cfg")
        conclusion, children = self.term(), self.array()
        self.finish()
        return Rule(family, self.binders, guards, children, conclusion)


class Mismatch(ValueError):
    pass


class Check:
    """Check argument compatibility, threading constraints through a rule.

    Each occurrence of a polymorphic function gets fresh parameters. Ty
    constructors are invariant. A coercion is allowed at a complete E port,
    never beneath seq, request, reply etc. α is rigid inside its rule.
    """
    def __init__(self, syntax):
        self.reader = syntax
        self.catalog = syntax.catalog
        self.fresh_ids, self.subst = {}, {}
        self.conversions = []
        self.ports = []

    def fresh(self, t):
        key = "?" + str(len(self.fresh_ids))
        self.fresh_ids[key] = t.line
        return ty(key)

    def resolve(self, kind):
        if kind.tag in self.subst:
            return self.resolve(self.subst[kind.tag])
        if not kind.args:
            return kind
        return ty(kind.tag, *map(self.resolve, kind.args))

    def require(self, t, actual, expected, allow=True):
        if expected is None:
            return
        x, y = self.resolve(actual), self.resolve(expected)
        if x == y:
            return
        if x.tag.startswith("?") or y.tag.startswith("?"):
            if y.tag.startswith("?"):
                x, y = y, x
            if x not in y.walk():
                self.subst[x.tag] = y
                return
        elif x.tag == y.tag and len(x.args) == len(y.args):
            for one, other in zip(x.args, y.args):
                self.require(t, one, other, False)
            return
        elif allow and self.catalog.converts(x, y):
            self.conversions.append((t.line, show(x), show(y)))
            return
        raise Mismatch(f"JTyped:{t.line} {t.tag} has {show(x)}, expected {show(y)}")

    def function(self, t, expected):
        name = self.reader.calls[id(t)]
        sig = self.catalog.sign[name]
        substitutions = {param: self.fresh(t) for param in sig.params}

        def instance(s):
            return substitutions[s.tag] if s.tag in substitutions else ty(s.tag, *map(instance, s.args))

        output = instance(sig.result)
        inputs = list(map(instance, sig.args))
        if t.tag == "op:@nil":
            self.require(t, substitutions["a"], self.reader.annotations[id(t)])
        # A contextual .reply/.seq/... can determine a parameter even before
        # the last operand, e.g. ret receiving a value coerced to a reply type.
        if sig.params and expected and self.resolve(expected).tag == output.tag:
            self.require(t, output, expected, False)
        for subterm, port in zip(t.args, inputs):
            self.typeof(subterm, port)
        self.ports.append((t.line, name, inputs, output))
        return output

    def typeof(self, t, expected=None):
        k, args = t.tag, t.args
        result = ty("Prop")
        if id(t) in self.reader.types:
            result = self.reader.types[id(t)]
        elif id(t) in self.reader.calls:
            result = self.function(t, expected)
        elif k.startswith("goal:"):
            ports = self.catalog.goals[k[5:]]
            if k == "goal:spec":
                index = self.fresh(t)
                ports = [*ports[:2], ty("request", index), ty("reply", index)]
            for x, port in zip(args, ports):
                self.typeof(x, port)
            result = ty("Judgment")
        elif k == "choose":
            self.typeof(args[0], ty("Prop"))
            result = self.reader.annotations.get(id(t), expected)
            if result is None:
                result = self.typeof(args[1])
            else:
                self.typeof(args[1], result)
            self.typeof(args[2], result)
        elif k in {"=", "≠"}:
            left = self.typeof(args[0])
            self.typeof(args[1], left)
        elif k == "holds":
            self.typeof(args[0], ty("bool"))
        elif k in {"¬", "∧", "∨"}:
            for x in args:
                self.typeof(x, ty("Prop"))
        elif k in {"∀", "∃"}:
            self.typeof(args[-1], ty("Prop"))
        elif k in {"parse-miss", "op:parse"}:
            self.typeof(args[0], ty("string"))
            self.typeof(args[1], ty("bool"))
            if k == "op:parse":
                self.typeof(args[2], ty("prog"))
                result = ty("bool")
        elif k == "op:@specret_out":
            self.typeof(args[0], ty("Ty"))
            self.typeof(args[1], ty("out"))
            result = ty("reply", ty("α"))
        elif k == "op:asType":
            result = self.reader.annotations[id(t)]
            self.typeof(args[0], result)
        else:
            raise Mismatch(f"JTyped:{t.line} unexpected node {k}")
        self.require(t, result, expected)
        return self.resolve(result)

    def check(self, rule):
        for guard in rule.guards:
            self.typeof(guard, ty("Prop"))
        for term in [*rule.children, rule.conclusion]:
            self.typeof(term, ty("Judgment"))
        for key, line in self.fresh_ids.items():
            if key not in self.subst:
                raise Mismatch(f"JTyped:{line} unresolved polymorphic parameter {key}")
        if len(self.ports) != len(self.reader.calls):
            raise Mismatch("unvisited typed application")
        return [(line, name, [show(self.resolve(x)) for x in args], show(self.resolve(out)))
                for line, name, args, out in self.ports]


# Catalogue of non-uniform transformations. Keep these visible in the
# evidence even when an entire designated change matches exactly.
DEFINE = "red_spec_call_object_define_props_"
EVAL_MISS = "red_spec_call_global_eval_1_string_not_parse"
CHOICES = {
    "red_expr_inequality_op_2": ["prim"] * 3,
    "red_spec_object_define_own_prop_3_undef_true": ["attributes"],
    "red_spec_env_record_implicit_this_value_1_object": ["value"],
}


def check_binders(name, source, typed, left, right, errors):
    if len(source.binders) != len(typed.binders):
        errors.append(f"binders {len(source.binders)} vs {len(typed.binders)}")
    for i, (token, new) in enumerate(typed.binders):
        j = right.slots[i]
        old_token, s = source.binders[j]
        expected = legacy_type(s)
        if name.startswith(DEFINE):
            if s in {"attributes", "specret attributes", "list (prop_name * attributes)"}:
                expected = legacy_type(s.replace("attributes", "descriptor"))
                right.changes.append(f"slot {j} {s} → {show(expected)}")
        if name == "red_spec_function_apply_get_args_3" and j == 4 and s == "object_loc":
            expected = ty("seq", ty("value"))
            right.changes.append("slot 4 object_loc → seq(value)")
        if s == "Type":
            right.changes.append(f"type slot {j} → α at {i}")
        if new != expected:
            errors.append(f"slot {j}: JRules:{old_token.line} {s} wants {show(expected)}, "
                          f"JTyped:{token.line} has {show(new)}")
    old_locals = [show(legacy_type(a)) for _, _, a in left.locals]
    new_locals = [show(a) for _, _, a in right.locals]
    if old_locals != new_locals and not (name == EVAL_MISS and old_locals == ["prog"] and not new_locals):
        errors.append(f"local binders {old_locals} vs {new_locals}")
    choices = [x[7:] for x in right.changes if x.startswith("choose:")]
    if choices != CHOICES.get(name, []):
        errors.append(f"unexpected explicit choose annotations {choices}")


def special_cases():
    # Both sides of the exception must have the *exact* argument identities
    # specified here. No wildcard stands for an unchecked subterm.
    x, y, local = ty("$0"), ty("$1"), ty("$local0")
    old = ty("∀", local, ty("¬", ty("holds", ty("op:parse", x, y, local))))
    pair = ty("op:,", ty("$7"), ty("$3"))
    items = ty("$9")
    return {
        (EVAL_MISS, "side[0]"):
            (old, ty("parse-miss", x, y), "∀p.¬parse → parseEntry cfg = some none"),
        (DEFINE + "5", "child[0]/2/3"):
            (ty("op:::", ty("op:++", items, pair), ty("op:nil")),
             ty("op:&", items, pair), "(list ++ pair)::nil → snoc(list,pair)"),
        (DEFINE + "6_cons", "child[0]/2/2"):
            (ty("op:descriptor_of_attributes", ty("$4")),
             ty("$4"), "pass descriptor directly"),
    }


SPECIAL = special_cases()


def check_terms(name, raw, new, changes, errors):
    def visit(a, b, path):
        case = SPECIAL.get((name, path))
        if case and (a, b) == case[:2]:
            changes.append(f"{path} JRules:{a.line}→JTyped:{b.line} {case[2]}")
            return
        if a.tag != b.tag or len(a.args) != len(b.args):
            errors.append(f"{path} JRules:{a.line} {a.short()} vs JTyped:{b.line} {b.short()}")
            return
        for i, (x, y) in enumerate(zip(a.args, b.args)):
            visit(x, y, f"{path}/{i}")

    for role, xs, ys in (("side", raw.guards, new.guards),
                         ("child", raw.children, new.children),
                         ("conclusion", [raw.conclusion], [new.conclusion])):
        if len(xs) != len(ys):
            errors.append(f"{role} count {len(xs)} vs {len(ys)}")
        for index, (x, y) in enumerate(zip(xs, ys)):
            visit(x, y, f"{role}[{index}]")


def catalog_from_files(types=None, functions=None):
    return Catalog(read(types, "JTypes"), read(functions, "JFunctions"))


def read(path, default):
    return (Path(path) if path else Path(__file__).with_name(default + ".lean")).read_text(encoding="utf-8")


def compare_typed(legacy=None, typed=None, functions=None, types=None):
    """Read the four modules, returning a per-constructor structural audit.

    'transformed' records designated, checked changes rather than silently
    equating them. 'discrepancy' denotes a different tree or type constraint
    failure. 'unparsed' denotes a rejected declaration. Shared signature or
    inventory defects are fatal. Optional input paths support isolated tests.
    """
    catalog = catalog_from_files(types, functions)
    raw, _ = positions(lex(read(legacy, "JRules"), False), False)
    new, _ = positions(lex(read(typed, "JTyped"), False), False, typed=True)
    if not raw or raw.keys() != new.keys():
        raise ValueError(f"inventory mismatch: legacy-only {sorted(raw.keys() - new.keys())}, "
                         f"typed-only {sorted(new.keys() - raw.keys())}")
    rows, names = {}, list(new)
    for i, (name, (group, a)) in enumerate(raw.items()):
        family, b = new[name]
        errors, status = [], "unparsed"
        evidence = (f"JRules.lean:{a[0].line}-{a[-1].line} "
                    f"JTyped.lean:{b[0].line}-{b[-1].line} {family}.{name}")
        if names[i] != name or group != family:
            errors.append(f"declaration order/family {group}.{name} vs {family}.{names[i]}")
        try:
            left = Lean(a[1:])
            source = left.rule(group)
            right = Typed(b[1:], catalog, source)
            target = right.rule(family)
            check_binders(name, source, target, left, right, errors)
            check_terms(name, source, target, right.changes, errors)
            check = Check(right)
            ports = check.check(target)
            overloaded = []
            for line, fn, args, out in ports:
                entry = catalog.sign[fn]
                if entry.symbol in {"apply", "++"}:
                    overloaded.append(f"{line} F.{fn}({','.join(args)}):{out} "
                                      f"JFunctions:{catalog.lines[fn]} JTypes:{entry.line}")
            evidence += (f" tree={fingerprint(target)} F={len(ports)} "
                         f"coercible-ports={len(check.conversions)}")
            if overloaded:
                evidence += " | " + " | ".join(overloaded)
            if right.changes:
                evidence += " | " + " | ".join(right.changes)
            status = "discrepancy" if errors else "transformed" if right.changes else "structured"
        except Mismatch as e:
            status = "discrepancy"
            errors.append(str(e))
        except (ValueError, KeyError) as e:
            errors.append(str(e))
        if errors:
            evidence += " | " + " | ".join(errors)
        rows[name] = dict(typed_status=status, typed_evidence=evidence, typed_discrepancies=errors)
    return rows
