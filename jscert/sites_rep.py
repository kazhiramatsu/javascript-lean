"""Project representation hypotheses, separately from clean-input evidence.

A signature permits projection only for a matching node route. Computed
operations need independent theorems about their actual stored values. The
witness builder below handles a subset of the totality theorem binders and
leaves the rest open. All produced terms are checked by Lean.
"""
import re
from pathlib import Path

import calls


class Projection:
    def __init__(self, ops):
        self.signatures = ops
        self.groups = {fn: group for group, fn in re.findall(
            r"\.apply \(\.(group\d+) \.([\w']+)\)", Path("JFunctions.lean").read_text())}
        self.routes = {(r["symbol"], r["arity"]): idx
                       for idx, r in enumerate(calls.table("operations.csv")) if r["route"] == "node"}

    def children(self, expr, rows, proof):
        view = "same"
        if expr.kind == "show":
            expr, = expr.children
            ty = rows[expr.fn]["result"] if expr.fn else ""
            if ty not in (".t_expr", ".t_stat", ".t_prog"):
                return
            view = ty.removeprefix(".t_")
        if not expr.fn or not expr.children:
            return
        row = rows[expr.fn]
        args = [x.text for x in expr.children]
        if row["route"] == "node":
            route = self.routes[row["symbol"], row["arity"]]
            names, types, _ = self.signatures[expr.fn]
            env = dict(zip(names, expr.types, strict=True))
            ts = ", ".join(calls.specialize(calls.show(t), env) for t in types)
            xs = ", ".join(x + ".val" for x in args)
            sig = f"(.{self.groups[expr.fn]} .{expr.fn})"
            head = f"operand (ts:=[{ts}]) (xs:=[{xs}]) {sig} .{view} r{route} rfl {proof}"
            for i, x in enumerate(expr.children):
                yield x, f"({head} {i} {x.text} rfl rfl)"
        elif view == "same":
            # out_ter normalizes its second argument. :: and & use the
            # list argument's .args. None of those inverses is sound.
            rules = {
                "ret_2": ("returnArgs", (".1", ".2")),
                "specret_val_2": ("replyArgs", (".1", ".2")),
                "dret_2": ("descriptorArgs", (".1", ".2")),
                "out_ter_2": ("terminalArgs", (".1", None)),
                "out_void_1": ("noResult", ("",)),
                "sym47": ("headOfCons", ("", None)),
                "sym38": ("lastOfSnoc", (None, "")),
            }
            if expr.fn in rules:
                name, selectors = rules[expr.fn]
                term = "(" + " ".join([name, *args, proof]) + ")"
                for x, sel in zip(expr.children, selectors, strict=True):
                    if sel is not None:
                        yield x, term + sel


WIDTH = {
    ".t_execution_ctx": "widthContext", ".t_ref": "widthRef",
    ".t_res": "widthRes", ".t_state": "widthState", ".t_prog": "widthProgram",
    ".t_funcbody": "widthBody", ".t_funcdecl": "widthDecl",
}

# Each binder pattern is the beginning of the as-yet unfilled suffix of a
# totality theorem. No theorem is invoked if any part of the suffix remains.
FORM = {
    "Int": "shapeInt", "Number": "shapeNumber", "List Nat": "shapeString",
    "Bool": "shapeBool", "Objects.Properties.Fields": "shapeDesc",
    "Objects.Descriptor": "shapeAttr", "Objects.Value": "shapeValue",
    "Datum": "shapePrim", "List T": "shapeList",
}


def next_binder(suffix, types):
    """Return argument index, theorem, number of witnesses, unmatched tail."""
    m = re.match(r" \(u(\d+) : ([\w. ]+)\) \(e\1 : x\1.val = .+? u\1\)+", suffix)
    if m and m[2] in FORM:
        return int(m[1]), FORM[m[2]], 2, suffix[m.end():]
    for name, template, n in [
        ("shapeData", " (v0 : Objects.Value) (w0 b0 c0 : Bool) (e0 : x0.val = .attr (.data v0 w0 b0 c0))", 5),
        ("shapeAccess", " (g0 s0 : Option Nat) (b0 c0 : Bool) (e0 : x0.val = .attr (.accessor g0 s0 b0 c0))", 5),
        ("shapeState", ' (objs env : T) (i : Int) (e0 : x0.val = .node "state" [objs,env,.z i])', 4),
        ("shapeObj", " (obj : IsObj x0.val)", 0),
        ("stateNext", " (i : Int) (next : x0.val.atN 2 = .z i)", 2),
        ("widthLiteral", ' (payload : ¬ (x0.val.tag == "literal_null") = true → 0 < x0.val.args.length)', 0),
    ]:
        if suffix.startswith(template):
            return 0, name, n, suffix[len(template):]
    m = re.match(r" \(len0? : \d+ < x0.val.args.length\)", suffix)
    if m and types[0] in WIDTH:
        return 0, WIDTH[types[0]], -1, suffix[m.end():]
    if suffix == " (presentArg : ¬ (x1.val == absent) = true → 0 < x1.val.args.length)":
        return 1, "widthOpt", 0, ""
    return None


def proof(row, expr, args, evidence, representations):
    suffix = row["statement"].split(" : Safe ")[0].split(".val.ok = true)")[-1]
    types = row["arguments"].split(";")
    steps, used, tail = [], list(evidence), []
    while suffix:
        binder = next_binder(suffix, types)
        if not binder:
            return None
        idx, method, n, suffix = binder
        arg = expr.children[idx].text
        rep = representations.get(arg)
        if not rep:
            return None
        used.append(rep)
        call = f"{method} {arg} {rep.proof}"
        if n > 0:
            witnesses = [f"w_{idx}_{j}" for j in range(n)]
            steps.append(f"obtain ⟨{', '.join(witnesses)}⟩ := {call}")
            tail.extend(witnesses)
        elif n == -1:
            tail.append(f"(by rw [{call}]; decide)")
        else:
            tail.append(f"({call})")
    term = " ".join(["@" + row["theorem"], *args, *(p.proof for p in evidence), *tail])
    return "(by " + "; ".join([*steps, f"exact ({term}).2"]) + ")", used
