"""Compare the surface constructors of JsPrettyRules.v and JRules.lean.

No generated inventory, generator or typed rule is input.  'structured' means
agreement of the compared trees, not Coq elaboration or a semantic theorem.
In particular m.op, m.sort and m.holds are parameters.  The source order,
implicit arguments and each binder's sort evidence are retained separately.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass, field
from hashlib import sha256
import json
from pathlib import Path
import re


JUDGMENTS = dict(javascript=2, prog=4, stat=4, expr=4, spec=4)
IDENT = r"[a-zA-Z_][\w']*"
NAME = re.compile(IDENT)
CQ = re.compile(r'\s+|\(\*|"(?:[^"]|"")*"|:=|=>|->|<>|<=|>=|::|\+\+|/\\|\\/|\|\||&&|'
                + IDENT + r'(?:\.' + IDENT + r')*|\d+|.', re.S)
LN = re.compile(r'\s+|/-|--[^\n]*|"(?:\\.|[^"\\])*"|'
                + IDENT + r'(?:\.' + IDENT + r')*|\d+|.', re.S)


@dataclass(frozen=True)
class Token:
    text: str
    line: int


def lex(source: str, coq: bool) -> list[Token]:
    """Strings are single tokens. Skip nested comments, keeping original lines."""
    syntax, opening, close = (CQ, "(*", "*)") if coq else (LN, "/-", "-/")
    bracket = re.compile(re.escape(opening) + "|" + re.escape(close))
    tokens = []
    pos, line = 0, 1
    while pos < len(source):
        m = syntax.match(source, pos)
        s, end = m[0], m.end()
        if s == opening:
            depth = 1
            while depth:
                b = bracket.search(source, end)
                if not b:
                    raise ValueError(f"unterminated comment at line {line}")
                end = b.end()
                depth += 1 if b[0] == opening else -1
        elif s == '"':
            raise ValueError(f"unterminated string at line {line}")
        elif not s.isspace() and not s.startswith("--"):
            tokens.append(Token(s, line))
        line += source.count("\n", pos, end)
        pos = end
    return tokens


@dataclass(frozen=True)
class Tree:
    tag: str                    # disjoint op:, goal:, $slot, and logical syntax
    args: tuple[Tree, ...] = ()
    line: int = field(default=0, compare=False)

    def walk(self):
        yield self
        for a in self.args:
            yield from a.walk()

    def shape(self):
        return [self.tag, *(a.shape() for a in self.args)]

    def short(self):
        return self.tag + (f"/{len(self.args)}" if self.args else "")


def at(t: Token | Tree, tag: str, *args: Tree):
    return Tree(tag, args, t.line)


def op(t: Token, *args: Tree):
    return at(t, "op:" + t.text, *args)


def goal(t: Token, name: str, *args: Tree):
    if JUDGMENTS.get(name) != len(args):
        raise ValueError(f"line {t.line}: invalid judgment {name}/{len(args)}")
    return at(t, "goal:" + name, *args)


@dataclass
class Rule:
    family: str
    binders: list
    guards: list[Tree]
    children: list[Tree]
    conclusion: Tree
    order: str = ""


class Reader:
    def __init__(self, tokens):
        self.tokens = tokens
        self.i = 0
        self.env = {}
        self.flags = set()
        self.binders = []

    def peek(self, offset=0):
        n = self.i + offset
        return self.tokens[n].text if n < len(self.tokens) else ""

    def take(self, expected=None):
        if self.i >= len(self.tokens):
            raise ValueError(f"line {self.tokens[-1].line}: unexpected end, wanted {expected}")
        t = self.tokens[self.i]
        if expected is not None and t.text != expected:
            raise ValueError(f"line {t.line}: wanted {expected!r}, got {t.text!r}")
        self.i += 1
        return t

    def eat(self, text):
        if self.peek() != text:
            return False
        self.take()
        return True

    def name(self):
        t = self.take()
        if not NAME.fullmatch(t.text):
            raise ValueError(f"line {t.line}: expected identifier, got {t.text!r}")
        return t

    def finish(self):
        if self.peek():
            t = self.take()
            raise ValueError(f"line {t.line}: extra input {t.text!r}")


# Coq notation levels in this file. Higher numbers bind more tightly here.
# In particular ++ and :: associate to the right at the same level.
POWER = {",": 1, r"\/": 2, "/\\": 3, "=": 5, "<>": 5, "<": 5, ">": 5,
         "<=": 5, ">=": 5, "||": 6, "&&": 7, "::": 8, "++": 8, "&": 8,
         "+": 9, "-": 9}
LOGIC = {r"\/": "∨", "/\\": "∧", "=": "=", "<>": "≠"}
RIGHT = {r"\/", "/\\", "::", "++"}
STOP = {"then", "else", "in", "with", "end"}


def proposition(t: Tree):
    if t.tag in {"=", "≠", "¬", "∧", "∨", "∀", "∃", "holds"}:
        return t
    if t.tag == "choose":
        cond, yes, no = t.args
        return at(t, "choose", cond, proposition(yes), proposition(no))
    return at(t, "holds", t)


def sort_text(tokens):
    text = " ".join(t.text for t in tokens)
    return text.replace("( ", "(").replace(" )", ")")


def implicit_name(s):
    return s.rstrip("0123456789'")


class Coq(Reader):
    def __init__(self, tokens, implicit):
        super().__init__(tokens)
        self.implicit = implicit
        self.locals = []
        self.local_depth = 0

    def bind(self, token, annotation=None):
        if token.text in self.env:
            self.flags.add("rebound")
        target = f"${len(self.binders)}"
        self.env[token.text] = at(token, target)
        self.binders.append((token, annotation or self.implicit.get(implicit_name(token.text))))

    def parameters(self):
        self.take("forall")
        while not self.eat(","):
            if not self.eat("("):
                self.bind(self.name())
                continue
            names = [self.name()]
            while not self.eat(":"):
                names.append(self.name())
            depth, start = 1, self.i
            while depth:
                t = self.take()
                depth += (t.text == "(") - (t.text == ")")
            text = sort_text(self.tokens[start:self.i - 1])
            for token in names:
                self.bind(token, (text, f"explicit:{token.line}"))

    def atom(self):
        t = self.take()
        if t.text == "(":
            if self.eat("="):
                self.flags.add("equality-section")
                a = at(t, "op:eqSection", self.expr())
            else:
                a = self.expr()
                if self.eat(":"):
                    self.flags.add("type-annotation")
                    a = at(t, "op:asType", a, op(self.name()))
            self.take(")")
        elif t.text == "@":
            self.flags.add("explicit-type-argument")
            a = at(t, "op:@" + self.name().text)
        elif t.text in self.env:
            v = self.env[t.text]
            a = Tree(v.tag, v.args, t.line)
        elif NAME.match(t.text) or t.text.isdigit() or t.text.startswith('"'):
            a = op(t)
        else:
            raise ValueError(f"line {t.line}: not a Coq atom: {t.text!r}")
        if self.eat("%"):
            scope = self.name().text
            self.flags.add("scope:" + scope)
            if a.tag in {"=", "≠"} and scope == "Z":
                # The surrounding scope is absent in JRules, unlike term scopes.
                self.flags.add("proposition-scope-erased")
            else:
                a = at(t, "op:%" + scope, a)
        return a

    def application(self):
        a, args = self.atom(), []
        while self.peek() not in STOP and (NAME.match(self.peek()) or
                self.peek().isdigit() or self.peek().startswith('"') or self.peek() in ("(", "@")):
            args.append(self.atom())
        if a.tag.startswith("op:red_"):
            return goal(a, a.tag[7:], *args)
        if not args:
            return a
        if a.tag.startswith("$"):
            self.flags.add("variable-application")
            return at(a, "op:apply", a, *args)
        if not a.tag.startswith("op:") or a.args:
            raise ValueError(f"line {a.line}: compound head {a.tag}")
        return at(a, a.tag, *args)

    def local(self, t):
        if t.text in self.env:
            self.flags.add("local-shadow")
        ref = at(t, "$local" + str(self.local_depth))
        self.local_depth += 1
        self.env[t.text] = ref
        self.locals.append((t, ref))
        return ref

    def quantified(self):
        self.flags.add("quantified")
        t, old, depth = self.take(), self.env.copy(), self.local_depth
        refs = [self.local(self.name())]
        while not self.eat(","):
            refs.append(self.local(self.name()))
        body = proposition(self.expr())
        self.env, self.local_depth = old, depth
        return at(t, "∃" if t.text == "exists" else "∀", *refs, body)

    def expr(self, limit=0):
        if self.peek() in ("forall", "exists"):
            return self.quantified()
        if self.peek() in ("If", "if"):
            t = self.take()
            self.flags.add("choose:" + t.text)
            condition = proposition(self.expr())
            self.take("then")
            yes = self.expr()
            self.take("else")
            return at(t, "choose", condition, yes, self.expr())
        if self.peek() == "~":
            a = at(self.take(), "¬", proposition(self.expr(4)))
        elif self.peek() == "match":
            a = self.match_guard(None)
        else:
            a = self.application()
        while POWER.get(self.peek(), -1) >= limit:
            t = self.take()
            if t.text == "=" and (self.peek() == "match" or
                    (self.peek(), self.peek(1)) == ("(", "match")):
                parens = self.eat("(")
                a = self.match_guard(a)
                if parens:
                    self.take(")")
                continue
            b = self.expr(POWER[t.text] + int(t.text not in RIGHT))
            if t.text in (r"\/", "/\\"):
                a, b = proposition(a), proposition(b)
            if t.text in LOGIC:
                a = at(t, LOGIC[t.text], a, b)
            else:
                a = op(t, a, b)
        return a


    def match_guard(self, result):
        """Expose the two branches of a Coq match as legacy side conditions.

        Only the option, attribute and list patterns in the reference file
        are supported. Check binders before reducing any pattern equations.
        """
        mark = self.take("match")
        self.flags.add("match-to-guard")
        scrutinee = self.expr()
        self.take("with")
        self.eat("|")
        if self.peek() == "nil":
            nil = self.take()
            self.take("=>")
            first = self.expr()
            self.take("|")
            old, depth = self.env.copy(), self.local_depth
            hd = self.local(self.name())
            cons = self.take("::")
            tl = self.local(self.name())
            self.take("=>")
            second = self.expr()
            self.take("end")
            self.env, self.local_depth = old, depth
            if (result is None or result.tag != "op:," or first.tag != "op:," or
                    second != at(mark, "op:,", hd, tl)):
                raise ValueError(f"line {mark.line}: cannot eliminate list match")
            # The legacy branch for cons binds no fresh variables. Pair
            # injectivity in Coq does not imply injectivity of arbitrary m.op.
            self.flags.add("pair-decomposition")
            x, y = result.args
            a, b = first.args
            empty = at(nil, "∧", at(nil, "=", scrutinee, op(nil)),
                       at(nil, "∧", at(a, "=", x, a), at(b, "=", y, b)))
            nonempty = at(cons, "=", scrutinee, op(cons, x, y))
            return at(mark, "∨", empty, nonempty)
        heads = ("None", "Some") if result is None else (
            "attributes_data_of", "attributes_accessor_of")
        branches = []
        for i, name in enumerate(heads):
            if i:
                self.take("|")
            constructor = self.take(name)
            if name == "None":
                self.take("=>")
                self.take("True")
                branches.append(at(constructor, "=", scrutinee, op(constructor)))
                continue
            old, depth = self.env.copy(), self.local_depth
            ref = self.local(self.name())
            self.take("=>")
            body = self.expr()
            self.env, self.local_depth = old, depth
            test = at(constructor, "=", scrutinee, op(constructor, ref))
            claim = proposition(body) if result is None else at(body, "=", result, body)
            branches.append(at(constructor, "∃", ref, at(body, "∧", test, claim)))
        self.take("end")
        return at(mark, "∨", *branches)

    def rule(self, family):
        self.parameters()
        order, guards, children = "", [], []
        self.premise_lines = []
        while True:
            if self.eat("let"):
                self.flags.add("let-substitution")
                k = self.name()
                self.take(":=")
                rhs = self.expr()
                self.take("in")
                if k.text in self.env:
                    self.flags.add("local-shadow")
                self.env[k.text] = rhs
                continue
            self.premise_lines.append(self.tokens[self.i].line if self.peek() else 0)
            t = self.expr()
            if not self.eat("->"):
                self.finish()
                if t.tag != "goal:" + family:
                    raise ValueError(f"line {t.line}: expected conclusion red_{family}")
                return Rule(family, self.binders, guards, children, t, order)
            if t.tag.startswith("goal:"):
                children.append(t)
                order += "J"
            else:
                guards.append(proposition(t))
                order += "S"


class Lean(Reader):
    """Read terms as written: a string argument of m.op is never re-parsed."""

    def string(self):
        t = self.take()
        if not t.text.startswith('"'):
            raise ValueError(f"line {t.line}: expected string, got {t.text}")
        return Token(json.loads(t.text), t.line)

    def binder(self, local=False):
        self.take("(")
        t = self.name()
        self.take(":")
        self.take("B")
        self.take("m")
        sort = self.string()
        self.take(")")
        if t.text in self.env or t.text in {"m", "choose"}:
            raise ValueError(f"line {t.line}: shadowing in legacy: {t.text}")
        if local:
            index = sum(a.tag.startswith("$local") for a in self.env.values())
            ref = at(t, "$local" + str(index))
            self.locals.append((t, ref, sort.text))
        else:
            ref = at(t, "$" + str(len(self.binders)))
            self.binders.append((t, sort.text))
        self.env[t.text] = ref
        return ref

    def array(self):
        self.take("[")
        args = []
        if not self.eat("]"):
            args.append(self.term())
            while self.eat(","):
                args.append(self.term())
            self.take("]")
        return args

    def term(self):
        t = self.take()
        if t.text.endswith(".val"):
            key = t.text[:-4]
            if key not in self.env:
                raise ValueError(f"line {t.line}: unbound {key}")
            return at(t, self.env[key].tag)
        if t.text != "(":
            raise ValueError(f"line {t.line}: unexpected term {t.text!r}")
        tag = self.peek()
        if self.eat("m.op"):
            a = op(self.string(), *self.array())
        elif self.eat("."):
            name = self.name()
            a = goal(t, name.text, *(self.term() for _ in range(JUDGMENTS.get(name.text, 0))))
        elif tag in {"¬", "m.holds"}:
            self.take()
            a = at(t, "¬" if tag == "¬" else "holds", self.term())
        elif tag in {"∀", "∃"}:
            self.take()
            old = self.env.copy()
            refs = [self.binder(True)]
            while not self.eat(","):
                refs.append(self.binder(True))
            a = at(t, tag, *refs, self.term())
            self.env = old
        elif self.eat("choose"):
            a = at(t, "choose", self.term(), self.term(), self.term())
        else:
            left = self.term()
            operator = self.take()
            if operator.text not in {"∧", "∨", "=", "≠"}:
                raise ValueError(f"line {t.line}: unexpected infix {operator.text}")
            a = at(operator, operator.text, left, self.term())
        self.take(")")
        return a

    def rule(self, family):
        self.locals = []
        while self.peek() == "(":
            self.binder()
        self.take(":")
        guards = []
        while self.peek() == "(":
            guards.append(self.term())
            self.take("→")
        self.take(family)
        self.take("m")
        conclusion = self.term()
        children = self.array()
        self.finish()
        return Rule(family, self.binders, guards, children, conclusion)


def positions(tokens, coq, *, typed=False):
    """Identify declarations independently of their names, within each family."""
    stops = []
    implicit = {}
    for i, t in enumerate(tokens[:-2]):
        x, y, z = t.text, tokens[i + 1].text, tokens[i + 2].text
        if coq and x == "Implicit" and y == "Type":
            j = i + 2
            while tokens[j].text != ":":
                j += 1
            k = j + 1
            while tokens[k].text != ".":
                k += 1
            for v in tokens[i + 2:j]:
                implicit[v.text] = (sort_text(tokens[j + 1:k]), f"Implicit Type:{t.line}")
        if coq and x in {"Inductive", "with"} and y.startswith("red_"):
            stops.append((i, "family", y[4:]))
        if not coq and x == "inductive":
            if y == "Applies":
                stops.append((i, "end", ""))
                break
            if not re.fullmatch("Family[0-9]+", y):
                raise ValueError(f"unexpected family {y} on line {t.line}")
            stops.append((i, "family", y))
        if x == "|" and (not coq or z == ":"):
            stops.append((i, "rule", y))
    if coq and tokens[-1].text == ".":
        stops.append((len(tokens) - 1, "end", ""))
    if not stops or stops[-1][1] != "end":
        raise ValueError("cannot delimit rule block")
    decls = {}
    family = None
    for (i, kind, name), (end, _, _) in zip(stops, stops[1:]):
        if kind == "family":
            family = name
            if coq:
                header = ("Inductive red_javascript : prog -> out -> Prop :=" if family == "javascript"
                          else "with red_spec : forall { T : Type } , state -> execution_ctx -> ext_spec -> specret T -> Prop :="
                          if family == "spec" else
                          f"with red_{family} : state -> execution_ctx -> ext_{family} -> out -> Prop :=")
            elif typed:
                header = f"inductive {family} ( cfg : Input ) : Judgment → List Judgment → Prop where"
            else:
                header = f"inductive {family} ( m : Model ) : Goal m.D → List ( Goal m.D ) → Prop where"
            if [t.text for t in tokens[i:end]] != header.split():
                raise ValueError(f"unexpected signature at line {tokens[i].line}: {name}")
        else:
            if not family or name in decls:
                raise ValueError(f"misplaced/duplicate declaration {name} on line {tokens[i].line}")
            decls[name] = (family, tokens[i + 1:end])
    return decls, implicit


def signatures(directory):
    """Collect *surface* arrows on syntax constructors, preserving provenance."""
    sig = {}
    for file in ("JsSyntax.v", "JsPrettyInterm.v"):
        tokens = lex((directory / file).read_text(encoding="utf-8"), True)
        for i, t in enumerate(tokens[:-3]):
            if t.text != "|" or tokens[i + 2].text != ":":
                continue
            name = tokens[i + 1].text
            if not NAME.fullmatch(name):
                continue
            args, depth, start = [], 0, i + 3
            for j in range(start, len(tokens)):
                s = tokens[j].text
                if s in {"with", "|", "."} or (s == "->" and not depth):
                    args.append(sort_text(tokens[start:j]))
                    if s != "->":
                        if not depth and NAME.fullmatch(args[-1]):
                            sig[name] = (args, f"{file}:{t.line}")
                        break
                    start = j + 1
                elif NAME.fullmatch(s) or s in ("(", ")", "*", "->"):
                    depth += (s == "(") - (s == ")")
                else:
                    break

    # Record fields, plus the explicitly typed primitives used for missing
    # argument sorts. Other operations remain opaque tree heads.
    syntax = (directory / "JsSyntax.v").read_text(encoding="utf-8")
    for m in re.finditer(r"Record (\w+) := (\w+) \{([^{}]+)\}", syntax):
        result, ctor, fields = m.groups()
        types = []
        for f in re.finditer(r"(\w+)\s*:\s*([\w ()*]+)(?:;|$)", fields):
            ty = f[2].strip()
            types.append(ty)
            sig[f[1]] = ([result, ty], "JsSyntax.v:" + str(1 + syntax.count(
                "\n", 0, m.start(3) + f.start())))
        if result in ("attributes_data", "attributes_accessor") and len(types) == 4:
            sig[ctor] = (types + [result], "JsSyntax.v:" + str(1 + syntax.count("\n", 0, m.start())))
    # Hints for argument positions whose declarations do not give explicit
    # arrow types. These only give constraints, never elaborated Coq types.
    common = {
        "lexical_env_alloc_decl": "state|lexical_env|lexical_env * state",
        "lexical_env_alloc_object": "state|lexical_env|object_loc|provide_this_flag|lexical_env * state",
        "execution_ctx_with_lex": "execution_ctx|lexical_env|execution_ctx",
        "execution_ctx_with_lex_same": "execution_ctx|lexical_env|execution_ctx",
        "execution_ctx_intro_same": "lexical_env|value|strictness_flag|execution_ctx",
        "decl_env_record_binds": "decl_env_record|prop_name|mutability|value|Prop",
        "callable": "state|value|option call|Prop",
        "is_callable": "state|value|Prop",
        "object_class": "state|object_loc|string|Prop",
        "object_new": "value|class_name|object",
        "prepost_op": "unary_op|(number -> number)|bool|Prop",
        "shift_op": "binary_op|bool|(int -> int -> int)|Prop",
    }
    for file, entries in [
        ("JsCommon.v", common), ("JsNumber.v", {"of_int": "int|number",
                                         "to_int32": "number|int", "to_uint32": "number|int"}),
        ("JsPreliminary.v", {"string_of_propname": "propname|prop_name"}),
        ("Shared.v", {"string_concat": "string|string|string"}),
    ]:
        text = (directory / file).read_text(encoding="utf-8")
        for n, s in entries.items():
            start = re.search(r"^(Definition|Parameter|Inductive) " + n + r"\b", text, re.M)
            if not start:
                raise ValueError(f"{file}: missing source anchor for {n}")
            key = "JsNumber." + n if file == "JsNumber.v" else n
            sig[key] = (s.split("|"), f"{file}:{1 + text.count(chr(10), 0, start.start())}:hint")
    return sig


def unparen(s):
    return s[1:-1] if s.startswith("(") and s.endswith(")") else s


def hints(rule, sig):
    """Propagate expected sorts from argument positions, not legacy labels."""
    uses = defaultdict(list)

    def actual(t):
        if t.tag.startswith("$"):
            if not t.tag.startswith("$local"):
                annotation = rule.binders[int(t.tag[1:])][1]
                if annotation:
                    return annotation[0]
            return next((s for s, _ in uses[t.tag] if s != "res"), "")
        if t.tag == "op:::":
            return actual(t.args[1])
        if t.tag in ("op:false", "op:true"):
            return "bool"
        if t.tag.startswith('op:"'):
            return "string"
        if t.tag == "choose":
            a, b = map(actual, t.args[1:])
            return a if a == b else ""
        if t.tag.startswith("op:") and t.tag[3:] in sig:
            types = sig[t.tag[3:]][0][len(t.args):]
            if len(types) == 1:
                return types[0]
            if types:
                return "(" + " -> ".join(types) + ")"
        return ""

    def visit(t, expected="", origin=""):
        if " -> " not in expected and " * " not in expected:
            expected = unparen(expected)
        k = t.tag
        if k.startswith("$"):
            if expected:
                uses[k].append((expected, origin))
            return
        if k == "op:object_method" and len(t.args) == 4:
            field = sig.get(t.args[0].tag[3:])
            if field:
                visit(t.args[3], field[0][-1], field[1])
        if k == "op:@specret_out":
            visit(t.args[0], "Type", "JsSyntax.v:specret")
        if k in ("=", "≠"):
            a, b = t.args
            visit(a, actual(b), f"equation:{t.line}")
            visit(b, actual(a), f"equation:{t.line}")
            return
        if k == "op:LibList.append" and expected.startswith("list "):
            for item in t.args:
                visit(item, expected, origin + ":append")
            return
        if k.startswith("op:") and k[3:] in sig:
            schema, where = sig[k[3:]]
            if len(schema) == len(t.args) + 1:
                for child, ty in zip(t.args, schema):
                    visit(child, ty, where)
                return
        if k.startswith("goal:"):
            sorts = (["prog", "out"] if k == "goal:javascript" else
                     ["state", "execution_ctx", "ext_" + k[5:],
                      "out" if k != "goal:spec" else ""])
            for child, ty in zip(t.args, sorts):
                visit(child, ty, k)
            return
        if k in {"op:ret", "op:specret_val"} and len(t.args) == 2:
            visit(t.args[0], "state", "ret")
            if expected.startswith("specret "):
                visit(t.args[1], unparen(expected[8:]), origin + ":ret")
                return
        if k == "op:Some" and expected.startswith("option "):
            visit(t.args[0], unparen(expected[7:]), origin + ":Some")
            return
        if k in {"op:::", "op:&"} and expected == "lexical_env":
            expected = "list env_loc"
        if k in {"op:::", "op:&"} and expected.startswith("list "):
            head, tail = t.args if k == "op:::" else reversed(t.args)
            visit(head, expected[5:], origin + ":element")
            visit(tail, expected, origin + ":tail")
            return
        if k == "op:," and " * " in expected:
            for child, ty in zip(t.args, unparen(expected).split(" * ", 1)):
                visit(child, ty, origin + ":pair")
            return
        for child in t.args:
            visit(child)

    for root in [rule.conclusion, *rule.children, *rule.guards]:
        visit(root)
    for _, annotation in rule.binders:
        if annotation and annotation[0] == "specret T":
            for index, (var, _) in enumerate(rule.binders):
                if var.text == "T":
                    uses["$" + str(index)].append(("Type", "JsSyntax.v:specret"))
    return uses


def reply_indices(rule, kinds, sig):
    """Track each implicit red_spec {T} independently of the legacy term.

    In this edition the index is recoverable from a declared response
    binder, a typed constructor argument, or an explicit return expression.
    This does not infer an index from the caller's expectations.
    """
    def payload(t):
        if t.tag.startswith("$"):
            i = int(t.tag[1:])
            if i < len(kinds):
                return kinds[i]["expected"].split(" & ")[0]
        if t.tag in {"op:vret", "op:dret"}:
            return "specret " + ("value" if t.tag == "op:vret" else "full_descriptor")
        if t.tag == "op:ret" and len(t.args) == 2:
            ty = payload(t.args[1])
            return "specret " + (f"({ty})" if " " in ty else ty) if ty else ""
        if t.tag == "op:@specret_out" and len(t.args) == 2 and t.args[0].tag.startswith("$"):
            i = int(t.args[0].tag[1:])
            return "specret " + kinds[i]["coq"] if i < len(kinds) else ""
        if t.tag == "op:,":
            return " * ".join(map(payload, t.args))
        if t.tag == "op:::" and len(t.args) == 2:
            return payload(t.args[1])
        if t.tag == "op:@nil" and t.args:
            return "list " + t.args[0].tag.removeprefix("op:")
        if t.tag.startswith('op:"'):
            return "string"
        if t.tag == "op:%Z":
            return "int"
        if t.tag.startswith("op:") and t.tag[3:] in sig:
            return sig[t.tag[3:]][0][-1]
        return ""

    rows = []
    for k, t in enumerate([rule.conclusion, *rule.children]):
        if t.tag == "goal:spec":
            code, output = t.args[2:]
            answer = payload(output)
            rows.append(dict(role="conclusion" if not k else f"child[{k - 1}]",
                             coq_line=t.line, head=code.tag, answer=answer))
    return rows


def flag_reply_uses(rows):
    # An index unlike all instances *written for this head* is a review site.
    # It is not an impossibility proof: red_spec_abort has a variable head.
    claims = defaultdict(dict)
    for row in rows.values():
        for site in row["reply_indices"]:
            if site["role"] == "conclusion" and site["answer"]:
                claims[site["head"]].setdefault(site["answer"], []).append(site["coq_line"])
    for row in rows.values():
        for site in row["reply_indices"]:
            choices = claims[site["head"]]
            if not site["answer"]:
                row["risk_flags"].append("unknown-reply-index")
            elif choices and site["answer"] not in choices and "specret T" not in choices:
                row["risk_flags"].append("reply-index-differs")
                row["evidence"] += (f" | Coq:{site['coq_line']} {site['head']} "
                                    f"uses {site['answer']} vs specific claims {choices}")
        row["risk_flags"] = sorted(set(row["risk_flags"]))


# Transparent definitions in JsSyntax.v. Do not apply these to compare two
# explicit labels: m.sort can distinguish the labels even for Coq aliases.
ALIASES = {
    "prop_name": "string", "class_name": "string", "strictness_flag": "bool",
    "provide_this_flag": "bool", "lexical_env": "list env_loc",
    "propdefs": "list (propname * propbody)", "label_set": "list label",
}
# Coercion edges relevant to the constructor slots, not a reconstruction of
# Coq's choice of a coercion path. A compatible sort can still be too narrow.
COERCIONS = {
    "int": ["number"], "number": ["prim"], "string": ["prim"], "bool": ["prim"],
    "prim": ["value"], "object_loc": ["value"], "value": ["resvalue"],
    "ref": ["resvalue"], "resvalue": ["res"], "attributes_data": ["attributes"],
    "attributes_accessor": ["attributes"], "attributes": ["full_descriptor", "descriptor"],
    "stat": ["ext_stat"], "expr": ["ext_expr"], "prog": ["ext_prog"],
}


def equivalent(sort):
    return re.sub(IDENT, lambda m: ALIASES.get(m[0], m[0]), unparen(sort))


def fits(s, expected):
    s, expected = equivalent(s), equivalent(expected)
    return s == expected or any(fits(a, expected) for a in COERCIONS.get(s, ()))


def difference(a, b, path):
    if a.tag != b.tag or len(a.args) != len(b.args):
        return f"{path} Coq:{a.line} {a.short()} vs Lean:{b.line} {b.short()}"
    for i, (x, y) in enumerate(zip(a.args, b.args)):
        if x != y:
            return difference(x, y, f"{path}/{a.tag}[{i}]")
    return ""


def bindings(cr, lr, p, q, sig, flags, errors):
    slots = hints(cr, sig)
    counts = Counter(t.tag for x in [*cr.guards, *cr.children, cr.conclusion] for t in x.walk())
    result = []
    if len(cr.binders) != len(lr.binders):
        errors.append(f"binder count Coq {len(cr.binders)} vs Lean {len(lr.binders)}")
    for i, (t, declared) in enumerate(cr.binders):
        key = "$" + str(i)
        name, legacy = lr.binders[i] if i < len(lr.binders) else (Token("", 0), "")
        uses = list(dict.fromkeys(slots.get(key, [])))
        if not counts[key]:
            flags.add("unused-term-binder")
        if declared:
            expected, origin = declared
            if legacy != expected:
                observed = f"Lean:{name.line} {legacy}" if legacy else "no Lean binder"
                errors.append(f"{key} {t.text} Coq:{t.line} {expected} ({origin}) vs {observed}")
        else:
            flags.add("inferred-sort")
            candidates = list(dict.fromkeys(s for s, _ in uses))
            expected = " & ".join(candidates)
            origin = "argument-positions"
            if not candidates:
                flags.add("unknown-sort")
            if legacy and not any(equivalent(s) == equivalent(legacy) for s in candidates):
                flags.add("narrower-than-use" if all(fits(legacy, s) for s in candidates)
                          else "incompatible-sort")
                if candidates and not all(fits(legacy, s) for s in candidates):
                    errors.append(f"{key} {t.text} Coq:{t.line} needs {uses} vs "
                                  f"Lean:{name.line} {legacy}")
        for s, site in uses:
            if legacy != s:
                if equivalent(legacy) == equivalent(s):
                    flags.add("transparent-alias")
                elif fits(legacy, s):
                    flags.add("coercion-context")
                elif site.startswith("equation:") and fits(s, legacy):
                    flags.add("equation-coercion")
                else:
                    flags.add("sort-context-conflict")
        result.append(dict(slot=key, coq=t.text, coq_line=t.line, lean=name.text, lean_line=name.line,
                           expected=expected, origin=origin, legacy=legacy, uses=uses, occurrences=counts[key]))
    labels = []
    if "pair-decomposition" not in flags:
        if len(p.locals) != len(q.locals):
            errors.append(f"local binder count Coq {len(p.locals)} vs Lean {len(q.locals)}")
        for (t, ref), (u, v, legacy) in zip(p.locals, q.locals):
            decl = p.implicit.get(implicit_name(t.text))
            expected = decl[0] if decl else next((s for s, _ in slots.get(ref.tag, [])), "")
            if not expected:
                flags.add("unknown-local-sort")
            elif expected != legacy:
                errors.append(f"{ref.tag} {t.text} Coq:{t.line} {expected} vs Lean:{u.line} {legacy}")
            labels.append(dict(coq=t.text, coq_line=t.line, lean=u.text, lean_line=u.line,
                               expected=expected, legacy=legacy))
    return result, labels


def inspect(cr, flags):
    """Syntactic checks on hypotheses. No solver or satisfiability claim."""
    if cr.conclusion in cr.children:
        flags.add("conclusion-premise")
    if len(set(cr.guards)) != len(cr.guards) or len(set(cr.children)) != len(cr.children):
        flags.add("repeated-premise")
    if "JS" in cr.order:
        flags.add("interleaved-premises")
    seen = set()

    def check(t, positive=True):
        if t.tag == "∧" and positive:
            for c in t.args:
                check(c)
            return
        if t.tag == "¬":
            return check(t.args[0], not positive)
        if t.tag in {"=", "≠"}:
            a, b = t.args
            positive ^= t.tag == "≠"
            if a == b:
                flags.add("reflexive-guard" if positive else "contradictory-guard")
            t = frozenset((a, b))
        if (t, not positive) in seen:
            flags.add("contradictory-guard")
        seen.add((t, positive))

    for guard in cr.guards:
        check(guard)
    for expr in [*cr.guards, *cr.children, cr.conclusion]:
        for t in expr.walk():
            if t.tag in {"¬", "≠"}:
                flags.add("negated")
            if t.tag in {"op:abort", "op:out_div", "op:res_throw", "op:res_return",
                         "op:res_break", "op:res_continue", "op:abrupt_res", "op:spec_error"}:
                flags.add("abrupt")
            if t.tag == "op:parse":
                flags.add("configuration-parse")
            if t.tag in {"op:++", "op:apply"}:
                flags.add("overloaded")
            if t.tag == "goal:spec":
                flags.add("implicit-reply-index")


def fingerprint(cr):
    # Include binding arity and all nested variable occurrences. Sort labels
    # are audited separately since the input often leaves them unspecified.
    data = [len(cr.binders), [t.shape() for t in cr.guards],
            [t.shape() for t in cr.children], cr.conclusion.shape()]
    return sha256(json.dumps(data, separators=(",", ":")).encode()).hexdigest()


def compare(coq_root: Path, legacy: Path | None = None) -> dict:
    """Audit a checkout (or its coq/ subdirectory) against legacy JRules.lean.

    Return one JSON-compatible record per constructor. Inventory defects are
    fatal. The optional legacy path is for independent negative controls.
    Paths within terms and $binder slots are zero-based. S/J in premise_order
    are a side condition and a recursive judgment, respectively.
    """
    root = Path(coq_root)
    if (root / "coq").is_dir():
        root = root / "coq"
    legacy = Path(legacy) if legacy else Path(__file__).with_name("JRules.lean")
    coq, implicit = positions(lex((root / "JsPrettyRules.v").read_text(encoding="utf-8"), True), True)
    lean, _ = positions(lex(legacy.read_text(encoding="utf-8"), False), False)
    if coq.keys() != lean.keys() or not coq:
        raise ValueError(f"inventory mismatch: Coq-only {sorted(coq.keys() - lean.keys())}, "
                         f"Lean-only {sorted(lean.keys() - coq.keys())}")
    sig = signatures(root)
    rows, lean_order = {}, list(lean)
    for index, (name, (family, raw)) in enumerate(coq.items()):
        group, encoded = lean[name]
        ordered = lean_order[index] == name
        row = dict(coq_line=raw[0].line, coq_end=raw[-1].line,
                   lean_line=encoded[0].line, lean_end=encoded[-1].line,
                   judgment=family, family=group, bindings=[], local_bindings=[],
                   premise_order="", reply_indices=[], discrepancies=[], risk_flags=[], status="unparsed")
        rows[name] = row
        flags, errors = set(), row["discrepancies"]
        location = (f"JsPrettyRules.v:{row['coq_line']}-{row['coq_end']} "
                    f"JRules.lean:{row['lean_line']}-{row['lean_end']} {group}.{name}")
        if not ordered:
            flags.add("declaration-order")
            errors.append(f"source ordinal {index} is {lean_order[index]} in Lean")
        try:
            p, q = Coq(raw[2:], implicit), Lean(encoded[1:])
            cr, lr = p.rule(family), q.rule(group)
            flags.update(p.flags)
            inspect(cr, flags)
            row["bindings"], row["local_bindings"] = bindings(cr, lr, p, q, sig, flags, errors)
            row["premise_order"] = cr.order
            row["premise_lines"] = p.premise_lines[:-1]
            row["reply_indices"] = reply_indices(cr, row["bindings"], sig)
            if "narrower-than-use" in flags:
                for v in row["bindings"]:
                    if v["origin"] == "argument-positions" and v["uses"] and all(
                            equivalent(v["legacy"]) != equivalent(s) for s, _ in v["uses"]):
                        location += f" {v['coq']}:{v['legacy']} narrower than {v['uses']}"
            row["coq_tree"], row["lean_tree"] = fingerprint(cr), fingerprint(lr)
            for role, a, b in [("side", cr.guards, lr.guards), ("child", cr.children, lr.children),
                               ("conclusion", [cr.conclusion], [lr.conclusion])]:
                if len(a) != len(b):
                    errors.append(f"{role} count Coq {len(a)} vs Lean {len(b)}")
                for j, (x, y) in enumerate(zip(a, b)):
                    if x != y:
                        errors.append(difference(x, y, f"{role}[{j}]"))
            row["status"] = "discrepancy" if errors else "structured"
            location += f" order={cr.order or '-'} slots={len(cr.binders)} tree={row['coq_tree']}"
        except ValueError as e:
            errors.append(str(e))
        row["risk_flags"] = sorted(flags)
        row["evidence"] = location + (" | " + " | ".join(errors) if errors else "")
    flag_reply_uses(rows)
    return rows
