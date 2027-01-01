"""Closed Coq surface fragment used for the source helper projection.

The reader has no fallback to a string constant or a default argument.
Every variable, parameter type, call arity and inserted coercion is checked.
This is a translator of the pinned syntax, not the Coq elaborator.
"""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re

if __package__:
    from .audit_coq import lex
else:
    from audit_coq import lex


PIN = "891828c11308350836cdb8e832e4d00ed3019d9c"
TLC = "1c0728037476db697b3b6a9480af4223b0f52077"
HASHES = {
    "Shared": "c43d7ed2bf84fd873916ebd0528420d451f7a18f6c1c4e1a5d8af12611ba1781",
    "JsNumber": "edfe9b89883d119d0d3aab18120479f9a774336e5f997b8a1594b909214f7838",
    "JsSyntax": "b6956d4be3f0fd99eafcf0eeb0b056eecdcfaacc80996aa73ab4783ffe6b5f7d",
    "JsSyntaxAux": "e9199c260032bbd5b61eb1727c8ab42c027720dd205f57638ce040bad57acd9a",
    "JsCommon": "5a90a76f5db169c0f21c1b955d889629623467696cc5acbfaf6eecb09fd32a1e",
    "JsPreliminary": "682552419413cdb6242602616b44d780cb39fb73c51b15f527dca7cad7b453b2",
    "JsInit": "6964357820f1bcb7e61ebf311ad58c54bf85a2617d16c4f9d031c86d3a0debb8",
    "JsSyntaxInfos": "64bf9e901ae65d31964a3fc819c8cc7019fb68ca7f5e36f1d367580c59bb5b56",
    "JsCommonAux": "8411ec60c48995bbe9593fa5b337201ce3995265e71929db54cff615bbf66c9a",
    "JsPrettyInterm": "6bad225b5a7c4cc4d00ebfb6c7b71d8bfce5389bdab344388a858071540a67f8",
    "JsPrettyIntermAux": "9eafb84aab931dce2ab82cd929cd9f7c146ec9ad8bbe3f39ed41c76662fa28a1",
    "JsPrettyRules": "f87564037cb01bbf8954586e0db09c1da90205085f3ea0d07ef63b3c25fbff82",
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


@dataclass(frozen=True)
class Clause:
    module: str
    start: int
    stop: int
    terms: tuple[str, ...]

    @property
    def kind(self):
        return self.terms[0]

    @property
    def name(self):
        return self.terms[1]

    @property
    def url(self):
        return (f"https://github.com/jscert/jscert/blob/{PIN}/coq/"
                f"{self.module}.v#L{self.start}-L{self.stop}")

    @property
    def source(self):
        return " ".join(self.terms) + "."


def read(root):
    base = Path(root) / "coq"
    declarations = []
    for module, digest in HASHES.items():
        source = (base / (module + ".v")).read_bytes()
        require(sha256(source).hexdigest() == digest, module + ": source does not match pin")
        ts = lex(source.decode(), True)
        for pos, tok in enumerate(ts):
            if tok.text not in {"Inductive", "Definition", "Fixpoint", "Coercion", "Implicit",
                                "Parameter", "Axiom", "Instance", "Admitted"}:
                continue
            if tok.text == "Implicit" and ts[pos + 1].text != "Type":
                continue
            end = next(j for j in range(pos + 1, len(ts)) if ts[j].text == ".")
            declarations.append(Clause(module, tok.line, ts[end].line,
                                       tuple(z.text for z in ts[pos:end])))
    return declarations


def single(decls, module, name):
    found = [d for d in decls if d.module == module and len(d.terms) > 1 and d.name == name]
    require(len(found) == 1, f"expected one declaration for {module}.{name}, got {len(found)}")
    return found[0]


class Reader:
    def __init__(self, tokens):
        self.tokens = tuple(tokens)
        self.at = 0

    @property
    def term(self):
        return self.tokens[self.at] if self.at < len(self.tokens) else None

    def pop(self):
        t = self.term
        require(t is not None, "unexpected end")
        self.at += 1
        return t

    def take(self, expected):
        if self.term != expected:
            return False
        self.at += 1
        return True

    def expect(self, expected):
        require(self.take(expected), f"expected {expected!r}, got {self.term!r}")

    def name(self):
        t = self.pop()
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_']*", t), f"identifier expected, got {t!r}")
        return t

    def done(self):
        self.expect(None)


@dataclass(frozen=True)
class Term:
    name: str
    args: tuple[Term, ...] = ()
    sort: str = ""
    implicit: bool = False

    def walk(self):
        yield self
        for child in self.args:
            yield from child.walk()


OPS = {"\\/": 1, "/\\": 2, "=": 3, "<>": 3, "<": 3}


class TermReader(Reader):
    def expression(self, minimum=1):
        if self.term in ("if", "ifb"):
            head = self.pop()
            cond = self.expression()
            self.expect("then")
            yes = self.expression()
            self.expect("else")
            return Term(head, (cond, yes, self.expression()))
        if self.take("let"):
            name = Term(self.name())
            self.expect(":=")
            rhs = self.expression()
            self.expect("in")
            return Term("let", (name, rhs, self.expression()))
        if self.take("match"):
            terms = [self.expression()]
            if self.take(","):
                terms.append(self.expression())
            self.expect("with")
            head = "match" + str(len(terms))
            while self.take("|"):
                patterns = [self.expression()]
                if self.take(","):
                    patterns.append(self.expression())
                self.expect("=>")
                terms.append(Term("=>", (*patterns, self.expression())))
            self.expect("end")
            return Term(head, tuple(terms))
        head = self.atom()
        args = []
        while self.term not in (None, "in", "then", "else", "end", "with", "|", "=>", ")", ",") \
                and self.term not in OPS:
            args.append(self.atom())
        if args:
            require(not head.args, "application with non-name head")
            head = Term(head.name, tuple(args))
        while self.term in OPS and OPS[self.term] >= minimum:
            op = self.pop()
            head = Term(op, (head, self.expression(OPS[op])))
        return head

    def atom(self):
        if self.take("("):
            t = self.expression()
            self.expect(")")
            return t
        t = self.pop()
        require(re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_'.]*|\"[A-Za-z]*\"", t),
                f"unsupported atom {t}")
        return Term(t)


# Source types remain distinct even where their Lean representation is identical.
DATA = {
    "literal": "Literal", "propname": "PropName", "mathop": "MathOp", "native_error": "Native",
    "prealloc": "Prealloc", "object_loc": "Location", "prim": "Prim", "value": "Val",
    "type": "Tag",
}
FUNCTIONS = {
    "Shared": {
        "string_concat": "string string string",
        "string_sub": "string int int string",
    },
    "JsCommon": {
        "convert_literal_to_prim": "literal prim",
        "convert_literal_to_value": "literal value",
        "type_of_prim": "prim type",
        "type_of": "value type",
        "same_value": "value value Prop",
    },
    "JsPreliminary": {
        "convert_number_to_bool": "number bool",
        "convert_string_to_bool": "string bool",
        "convert_prim_to_boolean": "prim bool",
        "convert_value_to_boolean": "value bool",
        "convert_prim_to_number": "prim number",
        "convert_number_to_integer": "number number",
        "convert_primitive_to_integer": "prim number",
        "convert_bool_to_string": "bool string",
        "convert_prim_to_string": "prim string",
        "equality_test_for_same_type": "type value value bool",
        "strict_equality_test": "value value bool",
        "inequality_test_number": "number number prim",
        "inequality_test_string": "string string bool",
        "inequality_test_primitive": "prim prim prim",
        "typeof_prim": "prim string",
        "string_of_propname": "propname string",
        "string_of_native_error": "native_error string",
    },
}
BUILTINS = {
    "true": "bool", "false": "bool", "True": "Prop", "False": "Prop",
    "EmptyString": "string", "String": "ascii string string", "decide": "Prop bool",
    "abs": "int nat", "substring": "nat nat string string", "String.append": "string string string",
}
CASTS = ("prim_bool", "prim_number", "prim_string", "value_prim", "object_loc_prealloc", "value_object")

@dataclass(frozen=True)
class Data:
    src: Clause
    constructors: dict[str, tuple[str, ...]]


def datatype(src):
    r = Reader(src.terms)
    r.expect("Inductive")
    name = r.name()
    require(name in DATA, "unknown datatype " + name)
    if r.take(":"):
        r.expect("Set")
    r.expect(":=")
    entries = {}
    while r.take("|"):
        c = r.name()
        require(c not in entries, "duplicate constructor " + c)
        types = []
        if r.take(":"):
            while True:
                typ = r.name()
                if not r.take("->"):
                    require(typ == name, "wrong constructor result " + c)
                    break
                types.append(typ)
        entries[c] = (*types, name)
    r.done()
    require(entries, "empty datatype")
    return Data(src, entries)


@dataclass(frozen=True)
class Definition:
    src: Clause
    args: tuple[Term, ...]
    body: Term


def parameters(decls):
    syms = {}
    for d in decls:
        if d.kind == "Parameter" and d.module == "JsNumber":
            r = Reader(d.terms[2:])
            r.expect(":")
            terms = [r.name()]
            while r.take("->"):
                terms.append(r.name())
            r.done()
            syms["JsNumber." + d.name] = tuple(terms)
    one = single(decls, "JsNumber", "one")
    require(one.terms == ("Definition", "one", ":=", "Fappli_IEEE.binary_normalize", "53", "1024", "eq_refl",
                              "eq_refl", "Fappli_IEEE.mode_NE", "1", "0", "false"), one.source)
    mult = single(decls, "JsNumber", "mult")
    require(mult.terms == ("Definition", "mult", ":", "number", "->", "number", "->", "number",
                           ":=", "Fappli_IEEE_bits.b64_mult", "Fappli_IEEE.mode_NE"), mult.source)
    syms["JsNumber.one"] = ("number",)
    syms["JsNumber.mult"] = ("number", "number", "number")
    char = single(decls, "Shared", "int_of_char")
    require(char.terms[2:] == (":", "Ascii.ascii", "->", "int"), char.source)
    syms["int_of_char"] = ("ascii", "int")
    # A changed result could still type-check via a different coercion
    # into prim. The concrete bridge uses these exact numeric interfaces.
    for name in ("nan", "zero", "neg_zero", "infinity", "neg_infinity"):
        require(syms.get("JsNumber." + name) == ("number",), "constant " + name)
    for name in ("absolute", "floor", "sign"):
        require(syms.get("JsNumber." + name) == ("number", "number"), "unary " + name)
    require(syms.get("JsNumber.lt_bool") == ("number", "number", "bool"), "lt_bool")
    require(syms.get("JsNumber.from_string") == ("string", "number"), "from_string")
    require(syms.get("JsNumber.to_string") == ("number", "string"), "to_string")
    return syms


class Language:
    def __init__(self, decls):
        self.decls = decls
        require(single(decls, "JsSyntax", "prop_name").terms[2:] == (":=", "string"), "prop_name alias")
        self.data = [datatype(single(decls, "JsSyntax", name)) for name in DATA]
        self.ctors = {"EmptyString": ("string",), "String": ("ascii", "string", "string")}
        self.casts = {}
        for d in self.data:
            for name, sig in d.constructors.items():
                require(name not in self.ctors, "ambiguous constructor " + name)
                self.ctors[name] = sig
        for name in CASTS:
            d = next(x for x in decls if x.kind == "Coercion" and x.module == "JsSyntax" and x.name == name)
            fr, to = self.ctors[name]
            declared = "JsNumber.number" if fr == "number" else fr
            require(d.terms[2:] == (":", declared, ">", "->", to), f"wrong coercion: {d.source}")
            self.casts[(fr, to)] = name
        self.externals = parameters(decls)
        self.sigs = {**self.ctors, **self.externals,
                     **{name: tuple(v.split()) for name, v in BUILTINS.items()}}
        self.defs = {}
        for module, declarations in FUNCTIONS.items():
            for name, signature in declarations.items():
                d = single(decls, module, name)
                self.defs[name] = self.definition(d, tuple(signature.split()))

    def definition(self, d, signature):
        require(d.kind in {"Definition", "Fixpoint"}, f"definition expected for {d.name}")
        params = d.terms[2:d.terms.index(":=")]
        body = d.terms[d.terms.index(":=") + 1:]
        if d.name == "string_concat":
            require(params == (":", "string", "->", "string", "->", "string") and
                    body == ("String.append",), d.source)
            params = ("s", "t")
            body = (*body, *params)
        elif d.name == "string_sub":
            require(params == ("s", "(", "n", "l", ":", "int", ")", ":", "string"), d.source)
            params = ("s", "n", "l")
        else:
            r = Reader(params)
            names = []
            implicit = {x.terms[2]: x.terms[4] for x in self.decls if
                        x.kind == "Implicit" and x.module == d.module and len(x.terms) == 5
                        and x.terms[3] == ":" and x.stop < d.start}
            if r.take("("):
                names.append(r.name())
                r.expect(":")
                r.expect(signature[0])
                r.expect(")")
            else:
                while r.term not in (":", None):
                    name = r.name()
                    base = re.sub(r"\d+$", "", name)
                    require(implicit.get(base) == signature[len(names)], f"{d.name}: type of {name}")
                    names.append(name)
            if r.take(":"):
                typ = r.name()
                require(signature[-1] == ("string" if typ == "prop_name" else typ), d.source)
            r.done()
            params = tuple(names)
        require(len(params) == len(signature) - 1 and len(params) == len(set(params)), d.source)
        env = dict(zip(params, signature[:-1]))
        reader = TermReader(body)
        tree = reader.expression()
        reader.done()
        if d.kind == "Fixpoint":
            require(d.name == "inequality_test_string", d.source)
            self.sigs[d.name] = signature
        term = self.term(env, tree, signature[-1])
        self.sigs[d.name] = signature
        return Definition(d, tuple(Term(x, (), env[x]) for x in params), term)

    def pattern(self, env, pat, expected):
        name = pat.name
        if name in self.ctors:
            *params, result = self.ctors[name]
            require(expected == result and len(pat.args) == len(params), "wrong pattern " + name)
            args = tuple(self.pattern(env, sub, x) for sub, x in zip(pat.args, params))
            return Term(name, args, result)
        require(not pat.args and name not in self.sigs and name not in env, "shadowed pattern " + name)
        if name != "_":
            require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_']*", name), "bad binding " + name)
            env[name] = expected
        return Term(name, (), expected)

    def term(self, env, t, expected=None):
        name, args = t.name, t.args
        if name in ("match1", "match2"):
            n = int(name[-1])
            lhs = tuple(self.term(env, x) for x in args[:n])
            arms = []
            for arm in args[n:]:
                require(len(arm.args) == n + 1, "wrong pattern count")
                local = env.copy()
                ps = tuple(self.pattern(local, p, v.sort) for p, v in zip(arm.args, lhs))
                rhs = self.term(local, arm.args[-1], expected)
                arms.append(Term("=>", (*ps, rhs), rhs.sort))
            require(arms and expected, "untyped match")
            return Term(name, (*lhs, *arms), expected)
        if name == "let":
            x, v, body = args
            require(x.name not in env and x.name not in self.sigs, "shadowing " + x.name)
            rhs = self.term(env, v)
            body = self.term(dict(env, **{x.name: rhs.sort}), body, expected)
            return Term(name, (Term(x.name, (), rhs.sort), rhs, body), body.sort)
        if name in ("ifb", "if"):
            test = self.term(env, args[0], "Prop" if name == "ifb" else "bool")
            yes = self.term(env, args[1], expected)
            no = self.term(env, args[2], yes.sort)
            return Term(name, (test, yes, no), yes.sort)
        if name in OPS:
            typ = "Prop" if name in ("\\/", "/\\") else ("int" if name == "<" else None)
            a = self.term(env, args[0], typ)
            b = self.term(env, args[1], a.sort)
            children, result = (a, b), "Prop"
        elif name in env or name.startswith('"'):
            require(not args, "arguments to " + name)
            children, result = (), env.get(name, "string")
        else:
            require(name in self.sigs, "unsupported reference " + name)
            *params, result = self.sigs[name]
            require(len(args) == len(params), f"arity of {name}")
            children = tuple(self.term(env, a, p) for a, p in zip(args, params))
        value = Term(name, children, result)
        if expected and expected != result:
            require((result, expected) in self.casts, f"unavailable coercion {result} → {expected} for {name}")
            value = Term(self.casts[(result, expected)], (value,), expected, True)
        return value
