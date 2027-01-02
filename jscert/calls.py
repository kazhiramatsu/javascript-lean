"""Generate the §2.1 call-site ledger, or independently verify it with --check.

typed.py supplies resolved trees in the replay directory. The verifier also
reads the constructors in JTyped.lean, without using the typed-rules.csv line
numbers or trusting the snapshot. This is a syntactic audit of the generated
fragment, not a Coq or Lean elaborator.

Locations use original 1-based premise numbers (0 for the conclusion). Paths
start at the root and take 1-based *operand* indices, excluding the head, cfg,
type parameters and quantifier binders. An implicit Coe chain is indexed from
its argument outwards. Calls in conclusion inputs are patterns, not evidence
that the helper actually ran. All branches, including negations, are scanned.
"""
import argparse
import csv
import json
import re
from collections import Counter
from dataclasses import dataclass
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def table(path):
    with open(path, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def groups(text):
    """Read the balanced prefix terms emitted by the two rule generators."""
    stack = [([], None)]
    for token in re.findall(r'"(?:[^"\\]|\\.)*"|[][(),]|[^][()",\s]+', text):
        if token in ("(", "["):
            stack.append(([], ")" if token == "(" else "]"))
        elif token in (")", "]"):
            items, close = stack.pop()
            require(close == token, f"unbalanced term {text}")
            stack[-1][0].append(items)
        else:
            stack[-1][0].append(token)
    require(len(stack) == 1, f"incomplete term {text}")
    return stack[0][0]


def term(text):
    (value,) = groups(text)
    return value


def show(tree):
    if isinstance(tree, str):
        return tree
    return "(" + " ".join(map(show, tree)).replace(" , ", ", ") + ")"


def observation(name, binders, guards, conclusion, children):
    """Called by typed.py at the point where the resolved terms are available."""
    return [name, groups(binders), list(map(term, guards)), term(conclusion),
            list(map(term, children))]


def operands(items):
    require(items[1::2] == [","] * (len(items) // 2) and
            (not items or len(items) % 2), f"bad list {items}")
    return items[::2]


def source_text(source):
    if isinstance(source, Path) or "\n" not in source:
        return Path(source).read_text()
    return source


def explicit_counts(source):
    """Map (family, constructor) to the raw multiset of F names."""
    return {(family, obs[0]): counts for family, obs, counts in constructors(source)}


def constructors(source):
    """Scan Family constructors directly, counting every literal F occurrence.

    This deliberately uses neither typed.py's splitting rules nor the tree
    traversal used to generate sites. Fail closed on new declaration layouts.
    """
    family = None
    lines = iter(source_text(source).splitlines())
    for line in lines:
        if line.startswith("inductive Applies "):
            return
        if line.startswith("inductive Family"):
            family = line.split()[1]
            continue
        if not family:
            continue
        require(line.startswith("  | red_") and line.endswith(" :"), line)
        name, header = line[4:-2].split(" ", 1)
        block = [line]
        guards = []
        for line in lines:
            block.append(line)
            if line.endswith(" →"):
                guards.append(term(line[:-2]))
            else:
                break
        owner, param, goal, children = groups(line)
        require(owner == family and param == "cfg", f"wrong family for {name}")
        explicit = Counter(re.findall(r"\bF\.([\w']+)", "\n".join(block)))
        yield family, [name, groups(header), guards, goal, operands(children)], explicit
    raise ValueError("missing end of Family constructors")


def schedule(rule, exprs, reference=None):
    """Undo grouping by kind and cross-check premise_order with the Coq text."""
    name, _, guards, goal, children = exprs
    raw = rule["coq"].split(",", 1)[1].strip()
    while raw.startswith("let "):
        raw = raw.split(" in ", 1)[1].strip()
    heads = [part.split()[0] for part in raw.split("->")]
    kinds = [x[4:] if x.startswith("red_") else "guard" for x in heads[:-1]]
    original = int(rule["guards"])
    previous = guards if reference is None else reference
    require(len(previous) == original, f"{name}: guard count")
    require(";".join(kinds) == rule["premise_order"] and
            len(kinds) == int(rule["premises"]) and
            kinds.count("guard") == original and
            len(children) + original == len(kinds), f"{name}: premise_order")
    gs, cs = iter(guards), iter(children)
    if guards != previous:
        # Edits may add, drop or replace guards. Keep only exact, unambiguous
        # matches at the original IDs. Child IDs never shift. Mixed schedules
        # would need an explicit insertion point for each new predicate.
        require(kinds[:original] == ["guard"] * original, f"{name}: edited mixed schedule")
        last = extra = 0
        for guard in guards:
            if previous.count(guard) == guards.count(guard) == 1:
                number = previous.index(guard) + 1
                require(number > last, f"{name}: reordered original guards")
                last = number
                yield number, "guard", guard
            else:
                extra += 1
                yield f"extra{extra}", "guard", guard
    for i, kind in enumerate(kinds, 1):
        if kind == "guard":
            if guards == previous:
                yield i, "guard", next(gs)
        else:
            child = next(cs)
            require(child[0] == "." + kind, f"{name}: child {i}")
            yield i, "child", child
    require(heads[-1] == rule["judgement"] == "red_" + goal[0][1:], name)
    yield 0, "conclusion", goal


def expansions(rules):
    """Recover the raw operand paths of erased operations before typed.rewrite.

    In particular the type binder of red_spec_abort is v3, not a call to
    'value' (a transient placeholder inside typed.py).
    """
    raw = Path("JRules.lean").read_text().splitlines()
    result = {}

    def visit(x, path):
        if not isinstance(x, list):
            return
        if x[0] == "m.op":
            symbol, args = json.loads(x[1]), operands(x[2])
            if symbol in ("int", "value", "asType", "@nil", "@specret_out"):
                result[name, i, role, path] = (symbol, args)
        elif len(x) == 3 and x[1] in ("=", "≠", "∧", "∨"):
            args = [x[0], x[2]]
        else:
            args = x[1:]
        for j, arg in enumerate(args, 1):
            visit(arg, path + (j,))

    for rule in rules:
        pos = int(rule["lean_line"]) - 1
        count = int(rule["guards"])
        name = rule["constructor"]
        lines = raw[pos:pos + count + 2]
        if not re.search(r'\(m\.op "(?:int|value|asType|@nil|@specret_out)"', "\n".join(lines)):
            continue
        require(lines[0].startswith("  | " + name + " "), name)
        family, model, goal, children = groups(lines[-1])
        require(family == rule["family"] and model == "m", name)
        source = [name, [], [term(x[:-2]) for x in lines[1:-1]], goal, operands(children)]
        for i, role, token in schedule(rule, source):
            visit(token, ())
    return result


def coercions(signatures):
    """Direct Coe edges. Evidence-only Has conversions are not F calls."""
    edges = {}
    for line in Path("JFunctions.lean").read_text().splitlines():
        if line.startswith("instance : Coe "):
            src, dst = groups(line.removeprefix("instance : Coe ").split(" := ")[0])
            helper = re.search(r"⟨F\.([\w']+)⟩", line)
            require(helper or "⟨a.val," in line, f"unknown coercion: {line}")
            require(src[0] == dst[0] == "E" and dst[1] not in edges.get(src[1], {}),
                    f"duplicate or malformed Coe: {line}")
            if helper:
                require(signatures[helper[1]] == ([], [src[1]], dst[1]),
                        f"Coe helper signature changed: {line}")
            edges.setdefault(src[1], {})[dst[1]] = helper[1] if helper else None
    return edges


def bind(env, binders):
    env = env.copy()
    for b in binders:
        if b == ["α", ":", "Ty"]:
            continue
        name, colon, e, typ = b
        require(colon == ":" and e == "E" and name not in env, f"bad binder {b}")
        env[name] = typ
    return env


def subst(t, env):
    if isinstance(t, list):
        return [subst(item, env) for item in t]
    if t in env:
        return subst(env[t], env)
    return t


@dataclass
class Node:
    syntax: object
    children: list
    params: dict
    casts: list


# Pure comparisons on raw T projections have neither Coe edges nor F calls.
RAW_GUARDS = {
    "Guard.prototype": (1, True),
    "Guard.badArgArray": (1, False),
    "Guard.singleItem": (1, False),
    "Guard.lengthMatch": (2, True),
    "Guard.stringWindow": (3, False),
    "Guard.changesKind": (2, False),
}


class Resolve:
    """Unify Ty parameters in the generated fragment, checking all arities.

    Constants are monomorphic except the declared Ty parameters a, b. Only
    outer E types can be coerced. Never lift a conversion through a list,
    option, request or reply. Reject ambiguous paths and unsolved variables.
    """
    def __init__(self, operations, edges, predicates):
        self.ops, self.edges, self.predicates = operations, edges, predicates
        self.count, self.solved = 0, {}

    def fresh(self):
        self.count += 1
        return f"?{self.count}"

    def resolve(self, t):
        result = show(subst(t, self.solved))
        require("?" not in result, f"unresolved type {result}")
        return result

    def unify(self, actual, target, outer=True):
        a, t = subst(actual, self.solved), subst(target, self.solved)
        if a == t:
            return []
        if isinstance(t, str) and t.startswith("?"):
            a, t = t, a
        if isinstance(a, str) and a.startswith("?"):
            require(a not in re.findall(r"\?\d+", show(t)),
                    f"recursive type {a} = {t}")
            self.solved[a] = t
            return []
        if isinstance(a, list) and isinstance(t, list):
            for left, right in zip(a, t, strict=True):
                self.unify(left, right, False)
            return []
        require(outer and isinstance(a, str) and isinstance(t, str), f"cannot unify {a} and {t}")
        paths = []

        def walk(src, steps, seen):
            if src == t:
                paths.append(steps)
            for dst, fn in self.edges.get(src, {}).items():
                if dst not in seen:
                    walk(dst, steps + [(dst, fn)], seen | {dst})

        walk(a, [], {a})
        require(len(paths) == 1, f"no unique Coe {a} -> {t}: {paths}")
        return paths[0]

    def tree(self, x, env, want):
        if isinstance(x, str):
            return Node(x, [], {}, self.unify(env[x], want))
        op, *args = x
        params = {}
        if isinstance(op, str) and op.startswith("F."):
            names, formals, result = self.ops[op[2:]]
            params = {name: self.fresh() for name in names}
            if args and isinstance(args[0], list) and args[0][1:2] == [":="]:
                name, _, typ = args.pop(0)
                self.unify(params[name], typ)
            types = [subst(t, params) for t in formals]
            result = subst(result, params)
        elif op in (".expr", ".stat", ".prog", ".spec", ".javascript"):
            types, result = [".t_state", ".t_execution_ctx"], "Judgment"
            if op == ".javascript":
                types = [".t_prog", ".t_out"]
            elif op == ".spec":
                r = self.fresh()
                types.extend([[".request", r], [".reply", r]])
            else:
                types.extend([".t_ext_" + op[1:], ".t_out"])
        elif op == "∃" and args[:2] == ["i", ","]:
            # The corrected accessor guard is a pure location test. It
            # neither calls F nor coerces its argument. Type-check that
            # exact form instead of skipping arbitrary existential bodies.
            require(len(args) == 6 and args[3:] == ["=", "Concrete.loc", "i"], x)
            name = args[2]
            require(isinstance(name, str) and name.endswith(".val")
                    and env.get(name[:-4]) == ".t_value", x)
            types, args, result = [], [], "Prop"
        elif op in ("∃", "∀"):
            require(args[-2] == ",", x)
            env = bind(env, args[:-2])
            types, result, args = ["Prop"], "Prop", args[-1:]
        elif op == "choose":
            result = self.fresh()
            if isinstance(args[0], list) and args[0][:3] == ["α", ":=", "E"]:
                result = args.pop(0)[3]
            types = ["Prop", result, result]
        elif op == "show":
            e, result, intro, value = args
            require((e, intro) == ("E", "from"), x)
            types, args = [result], [value]
        elif op == "abnormal":
            r, value = args
            result, types, args = [".reply", r], [".t_out"], [value]
        elif op == "parseEntry":
            require(x == ["parseEntry", "cfg", "v0.val", "v1.val", "=", "some", "none"], x)
            args, types, result = ["v0", "v1"], [".t_string", ".t_bool"], "Prop"
        elif op == "parses":
            require(args.pop(0) == "cfg", x)
            types, result = [".t_string", ".t_bool", ".t_prog"], "Prop"
        elif isinstance(op, str) and op in RAW_GUARDS:
            n, optional = RAW_GUARDS[op]
            require(all(isinstance(a, str) and a.endswith(".val") and a[:-4] in env
                        for a in args[:n]), x)
            require(args[n:-1] == (["=", "some"] if optional else ["="])
                    and args[-1] in ("true", "false"), x)
            types, args, result = [], [], "Prop"
        elif isinstance(op, str) and op in self.predicates:
            require(all(isinstance(arg, str) and arg in env for arg in args), x)
            if op == "normalCompletion":
                require([env[a] for a in args] == [".t_res"], x)
            if op == "canonicalStringBox":
                require([env[a] for a in args] == [".t_string", ".t_object"], x)
            if op == "validEvalFlag":
                require([env[a] for a in args] == [".t_bool", ".t_execution_ctx", ".t_bool"], x)
            types, args, result = [], [], "Prop"
        elif op in ("holds", "¬"):
            types, result = [".t_bool" if op == "holds" else "Prop"], "Prop"
        elif len(x) == 3 and x[1] in ("∧", "∨", "=", "≠"):
            typ = "Prop" if x[1] in ("∧", "∨") else self.fresh()
            types, result, args = [typ, typ], "Prop", [x[0], x[2]]
        else:
            raise ValueError(f"unsupported typed expression {x}")
        casts = self.unify(result, want)
        children = [self.tree(arg, env, t) for arg, t in zip(args, types, strict=True)]
        return Node(x, children, params, casts)


def signatures(entries):
    result = {}
    for row in entries:
        if row["function"] == "elaborated":
            continue
        parameters = re.search(r"\{([ab ]+) : Ty\}", row["statement"])
        names = parameters[1].split() if parameters else []
        args = row["arguments"].split(";") if row["arguments"] else []
        require(int(row["arity"]) == len(args), row)
        result[row["function"]] = names, list(map(term, args)), term(row["result"])
    return result


def specialize(text, env):
    return re.sub(r"\b(?:a|b|x\d+|token|x|t|r|o)\b", lambda m: env.get(m[0], m[0]), text)


def instantiate(entry, params, args):
    """Use the *actual* binders of the totality theorem, including witnesses."""
    head = "theorem " + entry["theorem"]
    if params:
        head += " {" + " ".join(params) + " : Ty}"
    types = entry["arguments"].split(";") if entry["arguments"] else []
    head += "".join(f" (x{i} : E {t})" for i, t in enumerate(types))
    assumptions, goal = entry["statement"].split(" : Safe ")
    formal_args = [f"x{i}" for i in range(len(types))]
    expected = "(@F." + entry["function"] + "".join(" " + x for x in [*params, *formal_args]) + ")"
    require(assumptions.startswith(head) and goal == expected, entry["statement"])
    env = {**params, **dict(zip(formal_args, args, strict=True))}

    return specialize(assumptions[len(head):].strip(), env), specialize(goal, env)


def elaboration(entry, args, path, nodes, source):
    """Retain raw obligations, even when no F call survives the rewrite."""
    # In JBoundary the statement in totality.csv is only the first line.
    # Complete it from the recorded source location before specialization.
    symbol = entry["symbol"]
    source_lines = Path(entry["module"] + ".lean").read_text().splitlines()
    line = int(entry["lean_line"]) - 1
    statement = " ".join("\n".join(source_lines[line:]).split(" := by", 1)[0].split())
    head = "theorem " + entry["theorem"] + " "
    require(statement.startswith(entry["statement"]) and statement.startswith(head), statement)
    body = statement[len(head):]
    if symbol in ("value", "int"):
        require(body.startswith(": "), statement)
        return ".t_" + symbol, "", body[2:]
    # Split after the final argument binder, not the colon within a binder.
    assumptions, sep, goal = body.rpartition(") : ")
    require(sep, statement)
    assumptions += ")"
    node = nodes[path]
    if symbol == "@specret_out":
        require(node == ["abnormal", "α", "v4"] and args == ["v3.val", "v4.val"], node)
        tp, env = "α", {"r": "α", "o": "v4"}
        inputs = ["(r : Ty)", "(o : E .t_out)"]
    elif symbol == "@nil":
        require(node == ["F.nil_0", ["a", ":=", ".t_value"]] and
                source[path + (1,)][0] == "value", node)
        tp, env = ".t_value", {"token": '(op {} "value" [])'}
        inputs = ["(token : T)"]
        left, right = goal.split(" = ", 1)
        goal = f"({left}) = {right}"
    else:
        require(symbol == "asType" and node[0] == "show", node)
        tp = source[path + (2,)][0]
        require(node[2] == ".t_" + tp and tp in ("value", "int"), node)
        env = {"x": show(node[-1]) + ".val", "t": f'(op {{}} "{tp}" [])'}
        tp, inputs = node[2], ["(x t : T)"]
    for binder in inputs:
        require(assumptions.count(binder) == 1, statement)
        assumptions = assumptions.replace(binder, "")
    needs = specialize(" ".join(assumptions.split()), env)
    return tp, needs, specialize(goal, env)


STRICT = {
    "red_spec_create_arguments_object_2_strict": ("v0", "v1"),
    "red_spec_creating_function_object_2_strict": ("v3", "v4"),
    "red_spec_creating_function_object_3": ("v3", "v4"),
    "red_spec_function_bind_7": ("v5", "v6"),
    "red_spec_function_bind_8": ("v6", "v7"),
}
SITE = "JsProof.JSCert.Typed.Total.strict_accessor_site"
KEY = ("constructor", "premise", "role", "path", "origin", "step")


def check_site(expressions):
    """Bind each discharged occurrence to its exact earlier premise.

    The Lean build and separate axiom audit, not a theorem-name match here,
    establish the proof. Do not promote all uses of the same totality lemma.
    """
    name, binders, guards, _, _ = expressions
    env = bind({}, binders)
    value, result = STRICT[name]
    require(env[value] == ".t_value" and env[result] == ".t_attributes", name)
    require(guards[:2] == [
        term(f"({value} = (F.value_object_1 (F.prealloc_throw_type_error_0)))"),
        term(f"({result} = (F.attributes_accessor_intro_4 {value} {value} (F.false_0) (F.false_0)))"),
    ], f"{name}: strict accessor guards changed")
    src = Path("JAccessorSite.lean").read_text()
    header = ("theorem strict_accessor_site (v : E .t_value) "
              "(first : v = F.value_object_1 F.prealloc_throw_type_error_0) : "
              "Safe (F.attributes_accessor_intro_4 v v F.false_0 F.false_0) := by")
    require("namespace JsProof.JSCert.Typed.Total\n" in src and
            header in " ".join(src.split()), f"check the statement of {SITE}")


def occurrences(rule, expressions, ops, edges, totals, expanded, reference, predicates):
    name, binders, _, _, _ = expressions
    env = bind({}, binders)
    scheduled = list(schedule(rule, expressions, reference))
    if name in STRICT:
        require([role for _, role, _ in scheduled[:2]] == ["guard", "guard"], name)
        check_site(expressions)
    for i, role, x in scheduled:
        resolver = Resolve(ops, edges, predicates)
        tree = resolver.tree(x, env, "Prop" if role == "guard" else "Judgment")
        sites, nodes = [], {}

        def record(path, origin, step, entry, params, needs, goal):
            proof = ""
            if name in STRICT and (i, role, path, origin) == (2, "guard", (2,), "explicit"):
                require(entry["function"] == "attributes_accessor_intro_4" and
                        entry["domain"] == "shape", name)
                proof = SITE
            if role == "guard":
                slot = "condition"
            else:
                slot = "result" if path[0] == len(x) - 1 else "input"
            position = ".".join(map(str, path))
            sites.append((path, dict(
                constructor=name, family=rule["family"], premise=str(i), role=role,
                slot=slot, path=position, origin=origin, step=str(step),
                pre_path=position if origin == "elaboration" else "",
                function=entry["function"], symbol=entry["symbol"], arity=entry["arity"],
                type_args=params, domain=entry["domain"], totality=entry["theorem"],
                requires=needs, goal=goal, proof=proof, status="proved" if proof else "open",
            )))

        def call(path, fn, args, params, step):
            entry = totals[fn]
            needs, value = instantiate(entry, params, args)
            type_args = ";".join(f"{k}={v}" for k, v in params.items())
            record(path, "implicit" if step else "explicit", step, entry, type_args,
                   needs, "Safe " + value)
            return value

        def visit(node, path):
            token = nodes[path] = node.syntax
            args = [visit(child, path + (j,)) for j, child in enumerate(node.children, 1)]
            if isinstance(token, list) and isinstance(token[0], str) and token[0].startswith("F."):
                params = {k: resolver.resolve(v) for k, v in node.params.items()}
                value = call(path, token[0][2:], args, params, 0)
            else:
                value = show(token)
            for step, (target, fn) in enumerate(node.casts, 1):
                if fn:
                    value = call(path, fn, [value], {}, step)
                else:  # Has.basicExpr etc. preserve T.val and do not invoke a helper.
                    value = f"(show E {target} from {value})"
            return value

        visit(tree, ())
        raw = expanded.get((name, i, role), {})
        for path, (symbol, args) in raw.items():
            entry = totals[symbol, str(len(args))]
            record(path, "elaboration", 0, entry, *elaboration(entry, args, path, nodes, raw))
        for _, row in sorted(sites, key=lambda v: v[0]):
            yield row


def entry_id(row):
    if row["function"] == "elaborated":
        return row["symbol"], row["arity"]
    return row["function"]


# Opaque rule guards. Their definitions are proved separately. No calls
# nested in the argument list may escape the occurrence inventory.
EXECUTION_PREDICATES = ("canPropagate", "validEvalFlag", "canonicalStringBox", "normalCompletion")


def scan(source, *, rules=None, revised=True, predicates=EXECUTION_PREDICATES, snapshot=None):
    """Return rows for Family declarations supplied as Lean text or a path.

    With revised=True, compare each guard list with the pinned JTyped.lean.
    Added and replaced guards get extra1, extra2, ... to avoid reusing a
    number from the original Coq premises. Predicates
    outside F may be declared here only for direct, uncoerced variable inputs.
    The original ledger uses revised=False and an empty predicate list.
    """
    rules = table("rules.csv") if rules is None else list(rules)
    entries = table("totality.csv")
    totals = {entry_id(r): r for r in entries}
    require(len(totals) == len(entries) == 1024, "totality.csv coverage")
    require(len(rules) == len({r["constructor"] for r in rules}), "duplicate constructor")
    ops = signatures(entries)
    edges = coercions(ops)
    expanded = {}
    for (name, i, role, path), info in expansions(rules).items():
        expanded.setdefault((name, i, role), {})[path] = info
    base = {}
    if revised:
        base = {obs[0]: obs[2] for _, obs, _ in constructors(Path("JTyped.lean"))}
    actual = list(constructors(source))
    if snapshot is None:
        snapshot = [obs for _, obs, _ in actual]
    rows = []
    for rule, obs, (family, exported, explicit) in zip(rules, snapshot, actual, strict=True):
        k = rule["constructor"]
        require(family == rule["family"] and k == obs[0] and obs == exported,
                f"{family}.{k}: resolved expressions differ from JTyped.lean")
        try:
            reference = base[k] if revised else None
            current = list(occurrences(rule, obs, ops, edges, totals, expanded, reference, predicates))
        except Exception as e:
            raise ValueError(f"{family}.{k}: {e}") from e
        scanned = Counter(r["function"] for r in current if r["origin"] == "explicit")
        require(scanned == explicit, f"{family}.{k}: {scanned - explicit}, {explicit - scanned}")
        rows.extend(current)
    keys = {tuple(r[col] for col in KEY) for r in rows}
    require(len(keys) == len(rows), "duplicate call site")
    return rows


def ledger(snapshot=None):
    rules = table("rules.csv")
    require(len(rules) == 938, "rules.csv coverage")
    rows = scan(Path("JTyped.lean"), rules=rules, revised=False, predicates=(), snapshot=snapshot)
    require(Counter(r["origin"] for r in rows) ==
            {"explicit": 4833, "implicit": 1685, "elaboration": 7}, "call totals")
    proven = [(r["constructor"], r["proof"]) for r in rows if r["proof"]]
    require(sorted(proven) == sorted((name, SITE) for name in STRICT), "strict accessor sites")
    referenced = {entry_id(r) for r in rows}
    unused = [{**row, "references": "0"} for row in table("totality.csv") if entry_id(row) not in referenced]
    return rows, unused


def compare(path, expected):
    with open(path, encoding="utf-8", newline="") as f:
        actual = csv.DictReader(f)
        require(actual.fieldnames == list(expected[0]), f"{path}: unexpected header")
        for i, (got, want) in enumerate(zip(actual, expected, strict=True), 2):
            if got != want:
                changed = [k for k in want if want[k] != got[k]]
                raise ValueError(f"{path}:{i}: {want.get('constructor')} {changed} differ")


def save(path, rows):
    with open(path, "w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def check():
    rows, unused = ledger()
    compare("calls.csv", rows)
    compare("unused-calls.csv", unused)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify existing CSVs without writing")
    if parser.parse_args().check:
        rows = check()
    else:
        rows, unused = ledger(json.loads(Path("typed-sites.json").read_text()))
        save("calls.csv", rows)
        save("unused-calls.csv", unused)
    print("calls", len(rows), Counter(r["origin"] for r in rows))
    print("domains", Counter(r["domain"] for r in rows))
    print("site proofs", Counter(r["status"] for r in rows))


if __name__ == "__main__":
    main()
