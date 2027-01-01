"""Read the position and sort of every binder in coqc's constructor types.

The type printer omits names of unused binders and alpha-renames shadowed
ones. Never use a name-keyed dictionary for the binder list. Stop after
the last telescope binder. Quantifiers inside a premise are not slots.
"""
from collections import Counter
import csv
import io
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
FAMILIES = ('red_javascript', 'red_prog', 'red_stat', 'red_expr', 'red_spec')


def require(b, why):
    if not b:
        raise ValueError(why)


def parse_types(text):
    parts = re.split(r"^@?(red_[\w']+)\s*:\s*", text, flags=re.M)
    require(not parts[0].strip(), "unexpected text before first type")
    keys = parts[1::2]
    require(len(keys) == len(set(keys)), "duplicate constructor")
    return dict(zip(keys, (" ".join(body.split()) for body in parts[2::2])))


def group(s):
    require(s.startswith("("), "missing binder group")
    depth = 0
    for pos, ch in enumerate(s):
        depth += (ch == "(") - (ch == ")")
        if depth == 0:
            return s[1:pos], s[pos+1:].lstrip()
    raise ValueError("unterminated binder group")


def telescope(s, n):
    out = []
    while len(out) < n:
        if s.startswith("forall "):
            s = s[7:].lstrip()
            if not s.startswith("("):
                body, s = s.split(",", 1)
                s = s.lstrip()
                names, t = body.split(" : ", 1)
                out.extend((name, t) for name in names.split())
                continue
            while s.startswith("("):
                body, s = group(s)
                names, t = body.split(" : ", 1)
                out.extend((name, t) for name in names.split())
            require(s.startswith(","), "missing end of binder list")
            s = s[1:].lstrip()
        else:
            # Closed type of an unused variable, printed without forall.
            ty, s = s.split(" -> ", 1)
            require(re.fullmatch(r"(?:\w+\.)+\w+", ty), "unexpected anonymous " + ty)
            out.append(("_", ty))
    require(len(out) == n, f"telescope length {len(out)} != {n}")
    return out, s


def clean(ty):
    ty = re.sub(r"(\w+\.)+", "", ty)
    return ty


def input_rows(text):
    types = parse_types(text)
    with (ROOT / "audit-rules.csv").open(encoding="utf8") as f:
        rows = list(csv.DictReader(f))
    require(len(rows) == 938 and list(types) == [*FAMILIES, *(r["constructor"] for r in rows)],
            "missing or reordered constructor types")
    for row in rows:
        name = row["constructor"]
        slots = json.loads(row["bindings"])
        try:
            got, body = telescope(types[name], len(slots))
        except Exception as exc:
            raise ValueError("failed at " + name) from exc
        for k,(slot,(x,ty)) in enumerate(zip(slots,got)):
            yield name, int(row["coq_line"]), k, slot["coq"], x, slot["legacy"], ty, slot["occurrences"]

# Independent type projection. Aliases are stated explicitly, especially
# nat versus the port's signed int, and the parametric spec answer type.
ATOM = {
    "nat": ".t_nat", "Z": ".t_int", "prop_name": ".t_string",
    "strictness_flag": ".t_bool", "provide_this_flag": ".t_bool",
    "label_set": "(.seq .t_label)", "class_name": ".t_string",
    "lexical_env": "(.seq .t_env_loc)", "propdefs": "(.seq (.pair .t_propname .t_propbody))",
    "value -> ext_expr": ".t_conv", "value -> ext_spec": ".t_specfn",
    "Z -> Z -> Z": ".t_bits", "number -> number": ".t_unary",
    "number -> number -> number": ".t_math", "Type": "Ty", "T": "α",
    "ext_spec": "(.request α)"
}


def project(t):
    if t in ATOM:
        return ATOM[t]
    if t.startswith("("):
        inner, rest = group(t)
        require(not rest, "trailing type")
        return project(inner)
    if " * " in t and "(" not in t:
        a, b = t.split(" * ", 1)
        return "(.pair " + project(a) + " " + project(b) + ")"
    for name, dest in (("list ", ".seq"), ("option ", ".opt"), ("specret ", ".reply")):
        if t.startswith(name):
            return "(" + dest + " " + project(t[len(name):]) + ")"
    require(re.fullmatch(r"\w+", t), "unknown type " + t)
    return ".t_" + t


def lean_types(path):
    found = {}
    for line in (ROOT / path).read_text(encoding="utf8").splitlines():
        m = re.match(r"  \| (red_[\w']+) (.*) :$", line)
        if not m:
            continue
        name, tail = m.groups()
        require(name not in found, "duplicate rule " + name)
        result = {}
        while tail:
            val, tail = group(tail)
            var, t = val.split(" : ", 1)
            require(var not in result, "duplicate slot " + name)
            result[var] = t.removeprefix("E ")
        found[name] = result
    require(len(found) == 938, "Lean rule count")
    return found


def pairs(text, file="JTyped.lean"):
    table = lean_types(file)
    for name,line,k,x,printed,legacy,t,occ in input_rows(text):
        var = "α" if t == "Type" else "v" + str(k)
        if line == 5108 and printed == "S0":
            printed = "S"  # 8.4 pretty-printer avoids a short name collision
        require(x == printed or (printed == "_" and occ == 0)
                or (line, k, x, printed) == (2170, 8, "o", "o0"),
                f"binder position changed {line} {k}: {x} vs {printed}")
        have = table[name].pop(var, "")
        yield line,k,x,printed,legacy,t,project(clean(t)),var,have,occ,name
    require(not any(table.values()), "unmatched Lean slots "+str([k for k in table if table[k]][:5]))
# Entries are keyed by the line of the original constructor and slot,
# never by binder spelling. Two different "o" slots occur at line 2170.
LENGTH = {(785, 7), (806, 7), (5099, 5)}
TYPED = {
    (2170, 8): "shadowed-output",
    (2689, 9): "data-coercion",
    (2751, 4): "narrower-argument",
    (3936, 3): "location-coercion",
    (4664, 5): "narrower-message",
}
DROPPED = {(2831, 2), (3520, 7), (3974, 5), (4173, 6), (4268, 1), (4274, 1), (4542, 5)}


def classify(line, slot, ty, projection, got, repaired):
    if projection == got:
        return "shape"
    edge = (line, slot)
    if ty == "list nat" and got == "(.seq .t_env_loc)":
        return "env_loc-is-nat"
    if edge in LENGTH and (projection, got) == (".t_nat", ".t_int"):
        return "length-guard"
    if edge in TYPED:
        return TYPED[edge]
    if repaired and edge in DROPPED and got == "":
        return "removed-by-repair"
    if 3511 <= line <= 3534 and projection.replace(".t_attributes", ".t_descriptor") == got:
        return "define-properties-patch"
    raise ValueError(f"unreviewed sort at {line}:{slot} {ty} vs {got}")


def render(text):
    data = io.StringIO()
    write = csv.writer(data, lineterminator="\n").writerow
    write(("constructor", "line", "slot", "source", "coq_name", "coq_sort",
           "legacy", "projected", "lean_name", "typed", "execution",
           "typed_comparison", "execution_comparison"))
    a = list(pairs(text))
    b = list(pairs(text, "JExecution.lean"))
    require(len(a) == len(b) == 6415, "unexpected number of binders")
    counter = Counter()
    for row, other in zip(a, b):
        line, k, x, printed, old, t, projected, var, ty, _, name = row
        ex = other[8]
        ref = classify(line, k, t, projected, ty, False)
        fixed = classify(line, k, t, projected, ex, True)
        counter[ref, fixed] += 1
        write((name, line, k, x, printed, t, old, projected, var, ty, ex, ref, fixed))
    require(counter["shape", "shape"] == 6386, "unexpected aligned slots")
    require(counter["shape", "removed-by-repair"] == 7, "changed repair slots")
    return data.getvalue().encode(), counter


def main(argv):
    text = Path(argv[0]).read_text(encoding="utf8")
    path = Path(__file__).with_name("binders.csv")
    encoded, stats = render(text)
    if argv[1:] == ["--write"]:
        path.write_bytes(encoded)
    elif argv[1:]:
        raise ValueError("expected an inventory and an optional --write flag")
    require(path.read_bytes() == encoded, "stale elaborated binder comparison")
    print("Elaborated binder comparisons", sum(stats.values()), stats)


if __name__ == "__main__":
    main(sys.argv[1:])
