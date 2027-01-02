"""Local assumption and data-flow checks for the pinned JSCert port.

No generator imports. Each legacy introduction must have precisely the
premises and result of its own inductive clause, with the same binders.
Successful matching does not establish rule viability or Coq equivalence.
See risks.md for the separate manual review and the execution relation.
"""
from __future__ import annotations

from collections import Counter
import csv
from dataclasses import dataclass
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent


def _require(ok, msg):
    if not ok:
        raise ValueError(msg)


def _rows(name):
    with (ROOT / (name + ".csv")).open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


def _read(name):
    return (ROOT / (name + ".lean")).read_text(encoding="utf-8").splitlines()


def _vars(s):
    return set(re.findall(r"\bv\d+\b", s))


def _split(s, delimiter):
    """Top-level split for the generated single-line applications and lists."""
    if not s:
        return []
    stack, parts = [], []
    start = 0
    for match in re.finditer(r'"(?:\\.|[^"\\])*"|.', s):
        ch = match.group()
        if ch in "([":
            stack.append({"(": ")", "[": "]"}[ch])
        elif ch in ")]":
            _require(stack and stack.pop() == ch, f"unmatched {ch} in {s}")
        elif ch == delimiter and not stack:
            parts.append(s[start:match.start()].strip())
            start = match.end()
    parts.append(s[start:].strip())
    _require(not stack and all(parts), f"malformed term: {s}")
    return parts


def _args(goal):
    _require(goal.startswith("(.") and goal.endswith(")"), goal)
    xs = _split(goal[1:-1], " ")
    _require(len(xs) == (3 if xs[0] == ".javascript" else 5), goal)
    return xs


@dataclass
class Clause:
    family: str
    binders: str
    guards: list[str]
    goal: str
    children: list[str]


def _clause(lines, at, name, parameter):
    pos = int(at) - 1
    prefix = f"  | {name} "
    header = lines[pos]
    _require(header.startswith(prefix) and header.endswith(" :"), f"{name}: clause header")
    binders = header[len(prefix):-2]
    guards = []
    pos += 1
    while lines[pos].endswith(" →"):
        guards.append(lines[pos].strip()[:-2])
        pos += 1
    family, param, goal, children = _split(lines[pos].strip(), " ")
    _require(param == parameter and children[0] == "[" and children[-1] == "]",
             f"{name}: conclusion")
    return Clause(family, binders, guards, goal, _split(children[1:-1], ","))


def _check_intro(lines, at, name, rule, parameter):
    """Compare the entire four-line theorem, including the proof arguments."""
    off = int(at) - 1
    bound = re.findall(r"\((v\d+|α) : ", rule.binders)
    _require(bound and len(set(bound)) == len(bound), f"{name}: repeated Lean binder")
    _require(_vars(" ".join([rule.goal] + rule.children + rule.guards)) <= set(bound),
             f"{name}: unbound variable")
    hs = [f"h{i}" for i in range(len(rule.guards))]
    ds = [f"d{i}" for i in range(len(rule.children))]
    ps = [f"({x} : {g})" for x, g in zip(hs, rule.guards)]
    ps += [f"({x} : Derives {parameter} {g})" for x, g in zip(ds, rule.children)]
    f = rule.family
    base = ("leaf", "one", "two")[len(ds)]
    args = " ".join(bound + hs)
    expected = [
        f"theorem {name} {rule.binders}",
        "    " + " ".join(ps) + " :",
        f"    Derives {parameter} {rule.goal} :=",
        f"  {base} (Applies.use{f} ({f}.{name} {args}))" + "".join(" " + d for d in ds),
    ]
    _require(lines[off:off+4] == expected, f"{name}: theorem differs from its constructor at {at}")


def _validate_indexes(raw, typed, review, modules):
    keys = list(typed)
    _require(len(keys) == 938 and set(raw) == set(keys) == set(review), "rule index coverage")
    for module, lines in modules.items():
        start = r"^theorem " if "Intro" in module else r"^  \| "
        actual = [m[1] for line in lines if (m := re.match(start + r"(red_[\w']+) ", line))]
        _require(Counter(actual) == Counter(keys), f"{module}: extra, duplicate or missing rules")


def _index(name, key="constructor"):
    rows = _rows(name)
    by_name = {r[key]: r for r in rows}
    _require(len(rows) == len(by_name), f"duplicate {key} in {name}")
    return by_name


def _audit_pair(plain, typed, review, modules):
    name = typed["constructor"]
    old = _clause(modules["JRules"], plain["lean_line"], name, "m")
    rule = _clause(modules["JTyped"], typed["lean_line"], name, "cfg")
    _check_intro(modules["JIntro"], review["intro_line"], name, old, "m")
    _check_intro(modules["JTIntro"], typed["intro_line"], name, rule, "cfg")
    order = plain["premise_order"].split(";") if plain["premise_order"] else []
    _require(plain["coq_line"] == typed["coq_line"] and rule.binders == typed["binders"]
             and plain["family"] == old.family == rule.family
             and review["premise_order"] == plain["premise_order"]
             and len(order) == int(plain["premises"])
             and len(rule.guards) == int(typed["guards"]) == int(plain["guards"])
             and len(rule.children) == int(typed["children"]), f"{name}: index mismatch")
    for r in [old, rule]:
        _require(order.count("guard") == len(r.guards)
                 and [p for p in order if p != "guard"] == [_args(c)[0][1:] for c in r.children]
                 and "red_" + _args(r.goal)[0][1:] == typed["judgement"],
                 f"{name}: premise kinds or goal changed")
    return rule, order


# Pinned locations are review notes, not purported derivability decisions.
# Keep the distinction between a faulty branch, its competitor, and an
# intentionally empty Coq judgment. See the numbered cases in risks.md.
_CASES = {
    "boolean-result": ("defect", [4542]),
    "properties-result": ("defect", [3520]),
    "array-class": ("defect", [4220]),
    "finally": ("defect", [124]),
    "discarded-completion": ("defect", [428, 880, 4341, 4364, 4369, 4413, 4422]),
    "string-wrapper": ("defect", [4461]),
    "string-index": ("defect", [5104, 5108]),
    "accessor-result": ("defect", [923, 936]),
    "equality-type": ("defect", [1400]),
    "switch": ("defect", [534]),
    "generic": ("defect", [2015]),
    "shrink": ("defect", [2208, 2214]),
    "signed-zero": ("defect", [2189, 2195, 4185, 4194]),
    "object-create": ("defect", [3433, 3439]),
    "apply": ("defect", [3974]),
    "array-item": ("defect", [4173]),
    "state": ("defect", [2831, 4268, 4274]),
    "eval": ("defect", [3291, 3296]),
    "empty": ("empty", [4771, 4775]),
    "rebind": ("review", [2170, 4530, 4590]),
    "caller": ("review", [3881, 3886, 3891]),
    "accessor": ("review", [3017, 3060, 3067, 3122, 3129, 4052, 4059]),
    "conversion": ("review", [4838, 4843]),
}
_NOTES = {at: (status, key) for key, (status, lines) in _CASES.items() for at in lines}
# The correct throw/no-catch route competes with the old generic abort rule.
_NOTES[695] = ("review", "finally")


def _surface_guards(guards):
    """Syntactic checks only. Do not assume that an arbitrary F call is total."""
    positive, negative = set(), set()
    flags = set()
    for guard in guards:
        body = guard[1:-1]
        if body.startswith("¬ "):
            negative.add(body[2:])
        else:
            positive.add(guard)
        terms = _split(body, " ")
        if len(terms) == 3 and terms[1] in {"=", "≠"}:
            a, b = sorted((terms[0], terms[2]))
            key = (a, b)
            (positive if terms[1] == "=" else negative).add(key)
            if a == b:
                flags.add("reflexive-equality" if terms[1] == "=" else "self-disequality")
        if "¬" in guard or "≠" in guard:
            flags.add("negative")
        if "∀" in guard or "∃" in guard:
            flags.add("quantified")
    if positive & negative:
        flags.add("opposed-guards")
    return flags


def _scan(rule, order, row, shape):
    args = _args(rule.goal)
    input_vars = _vars(" ".join(args[:-1]))
    guards = " ".join(rule.guards)
    other = " ".join(rule.children)
    uses = _vars(guards + " " + other)
    flags = _surface_guards(rule.guards)
    notes = []
    if rule.goal in rule.children:
        flags.add("direct-circularity")
    output_only = _vars(args[-1]) - (input_vars | uses)
    if output_only:
        flags.add("free-output")
        notes.append("output only " + ",".join(sorted(output_only)))
    unused = _vars(rule.binders) - (uses | _vars(rule.goal))
    if unused:
        flags.add("unused")
        notes.append("unused " + ",".join(sorted(unused)))
    outer = row["coq"].split(",", 1)[0]
    names = re.findall(r"[\w']+", re.sub(r":[^)]*\)", ")", outer))
    if len(set(names)) != len(names) or set(names) & set(re.findall(r"\blet ([\w']+) :=", row["coq"])):
        flags.add("rebinding")
    count = Counter(re.findall(r"\bv\d+\b", " ".join([rule.goal, guards, other])))
    if any(count[v] == 1 for g in rule.guards if "≠" in g for v in _vars(g)):
        flags.add("single-use-disequality")
    # Include a whole guard if it has a negative subexpression. This
    # over-approximates the set of functions occurring in negative position.
    for number, guard in enumerate(rule.guards, 1):
        names = shape.intersection(re.findall(r"\bF\.(\w+)", guard))
        if names and ("¬" in guard or "≠" in guard):
            flags.add("negative-and-shape")
            notes.append(f"guard {number} " + ",".join(sorted(names)))

    known = set(input_vars)
    children = [_args(c) for c in rule.children]
    guards_it, children_it = iter(rule.guards), iter(children)
    for index, role in enumerate(order, 1):
        if role == "guard":
            known.update(_vars(next(guards_it)))
        else:
            sub = next(children_it)
            loose = _vars(" ".join(sub[:-1])) - known
            if loose:
                flags.add("free-child-input")
                notes.append(f"premise {index} input " + ",".join(sorted(loose)))
            known.update(_vars(sub[-1]))
    if len(children) == 2:
        fst, snd = children
        if fst[-1] not in _vars(" ".join(snd[:-1])):
            flags.add("missing-intermediate")
        if fst[1] != snd[1]:
            flags.add("different-child-state")
    if children and args[-1] != children[-1][-1]:
        flags.add("dropped-final-answer")
    status, case = _NOTES.get(int(row["coq_line"]), ("screened", None))
    if case:
        flags.add(case)
        notes.append(f"risks.md#{case}")
    hazards = {"free-output", "single-use-disequality", "missing-intermediate",
               "free-child-input", "dropped-final-answer", "direct-circularity",
               "opposed-guards", "self-disequality"}
    _require(status != "screened" or not flags & hazards, f"{row['constructor']}: {sorted(flags)}")
    return status, flags, notes


def inspect_rules() -> dict:
    """All or error. Return per-constructor scalar fields for audit-rules.csv."""
    raw = _index("rules")
    typed = _index("typed-rules")
    review = _index("review", "rule")
    modules = {k: _read(k) for k in ("JRules", "JIntro", "JTyped", "JTIntro")}
    _validate_indexes(raw, typed, review, modules)
    shape = {r["function"] for r in _rows("totality") if r["domain"] == "shape"}
    _require(len(shape) == 124, "check partial-operation inventory")
    result = {}
    seen = set()
    for name, t in typed.items():
        rule, order = _audit_pair(raw[name], t, review[name], modules)
        status, flags, notes = _scan(rule, order, raw[name], shape)
        seen.add(int(t["coq_line"]))
        result[name] = dict(
            assumption_check=f"exact introductions ({len(rule.guards)} guards, {len(rule.children)} children)",
            risk_flags=";".join(sorted(flags)),
            risk_status=status,
            risk_evidence=" | ".join([f"JIntro:{review[name]['intro_line']}", f"JTIntro:{t['intro_line']}"] + notes),
        )
    _require(set(_NOTES) <= seen, f"stale review locations: {sorted(set(_NOTES) - seen)}")
    return result
