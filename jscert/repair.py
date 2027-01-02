"""Generate the separately named rule set used for program derivations.

Do not change JRules or JTyped when correcting runtime behaviour. Keeping
those relations available makes counterexamples reproducible at every replay.
"""
import csv
import hashlib
import re
from pathlib import Path

import guard_repairs

NAMESPACE = "JsProof.JSCert.Typed.Execution"
STRING_BOUNDS = {"red_spec_object_get_own_prop_string_6_" + direction
                 for direction in ("inbounds", "outofbounds")}
ACCESSORS = {"red_expr_object_3_get", "red_expr_object_3_set"}
# In these seven source clauses R has type res, so out_ter S R can
# represent a throw. The corresponding JSRef tests stop before resuming.
DISCARD = {
    "red_stat_for_var_1": "v3",
    "red_expr_array_add_length_4": "v4",
    "red_spec_call_array_proto_pop_3_empty_2": "v3",
    "red_spec_call_array_proto_pop_3_nonempty_4": "v8",
    "red_spec_call_array_proto_pop_3_nonempty_5": "v4",
    "red_spec_call_array_proto_push_4_nonempty_3": "v8",
    "red_spec_call_array_proto_push_6": "v4",
}
NOTES = {
    **{name: "resume only after a normal completion" for name in DISCARD},
    **{name: "require the freshly constructed accessor to be an object" for name in ACCESSORS},
    "red_spec_equal_1_diff_type": "exclude peers already handled by same-type equality",
    **{name: "reject wrapped negative indices and false string lengths" for name in STRING_BOUNDS},
    "red_spec_call_bool_proto_to_string_bool": "return the computed text",
    "red_spec_call_object_define_props_4": "return the continuation outcome",
    "red_spec_construct_string_2": "allocate the exact fresh String wrapper",
    "red_stat_abort": "dispatch terminating try and for-body results to their continuations",
    "red_spec_call_global_eval_1_string_parse": "derive the strictness for parsing",
    "red_spec_call_global_eval_1_string_not_parse": "derive the strictness for syntax errors",
    "red_spec_call_array_is_array_3": "exclude the Array class",
}
GATES = {
    **{name: f"(normalCompletion {slot})" for name, slot in DISCARD.items()},
    **{name: "(∃ i, v6.val = Concrete.loc i)" for name in ACCESSORS},
    "red_spec_equal_1_diff_type": "(v4 ≠ v5)",
    **{name: "(Guard.stringWindow v2.val v3.val v4.val = true)" for name in STRING_BOUNDS},
    "red_spec_construct_string_2": "(canonicalStringBox v6 v7)",
    "red_stat_abort": "(canPropagate v2)",
    "red_spec_call_global_eval_1_string_parse": "(validEvalFlag v5 v4 v1)",
    "red_spec_call_global_eval_1_string_not_parse": "(validEvalFlag v4 v3 v1)",
    "red_spec_call_array_is_array_3": "(v2 ≠ (F.lit7))",
}
EXPECTED = guard_repairs.FIXES | set(NOTES)


def replace_one(s, old, new):
    if s.count(old) != 1:
        raise ValueError(f"Expected a single occurrence of {old!r} in {s!r}")
    return s.replace(old, new)


def fix(name, s):
    s = guard_repairs.fix(name, s)
    if name in ACCESSORS:
        header, rest = s.split("\n", 1)
        return header + "\n      " + GATES[name] + " →\n" + rest
    if name in GATES:
        if name in DISCARD:
            slot = DISCARD[name]
            if f"({slot} : E .t_res)" not in s or f"(F.out_ter_2 v1 {slot})" not in s:
                raise ValueError(f"{name}: result binder no longer occupies the expected slot")
        start, conclusion = s.rsplit("\n", 1)
        return start + "\n      " + GATES[name] + " →\n" + conclusion
    if name == "red_spec_call_bool_proto_to_string_bool":
        s = replace_one(s, " (v5 : E .t_out)", "")
        return replace_one(s, " v5) []", " (F.out_ter_2 v0 (F.value_prim_1 (F.prim_string_1 v4)))) []")
    if name == "red_spec_call_object_define_props_4":
        s = replace_one(s, " (v7 : E .t_out)", "")
        return replace_one(s, " v7)]", " v6)]")
    return s


def introduction(name, family, clause):
    """Preserve the new binder order and thread the same children in order."""
    header, *guards, result = clause.splitlines()
    binders = header.split(" " + name + " ")[1].removesuffix(" :")
    values = re.findall(r"\((v\d+|α) : ", binders)
    if not all(g.endswith(" →") for g in guards):
        raise ValueError(name)
    goal, bracket = result.strip().split(family + " cfg ")[1].split(") [", 1)
    children = [] if bracket == "]" else re.split(
        r", (?=\(\.(?:javascript|stat|prog|spec|expr) )", bracket[:-1])
    hypotheses = [f"(h{i} : {g.strip()[:-2]})" for i, g in enumerate(guards)]
    values += [f"h{i}" for i in range(len(guards))]
    hypotheses += [f"(d{i} : Derives cfg {x})" for i, x in enumerate(children)]
    helper = ("leaf", "one", "two")[len(children)]
    applied = f"(Applies.use{family} ({family}.{name} {' '.join(values)}))"
    proof = " ".join([helper, applied] + [f"d{i}" for i in range(len(children))])
    return (f"theorem {name} {binders}\n    {' '.join(hypotheses)} :\n"
            f"    Derives cfg {goal}) :=\n  {proof}")


def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()


def generate():
    src = Path("JTyped.lean").read_text().splitlines()
    out = ["import JGuardFacts", "import JRouting", "namespace " + NAMESPACE]
    intro = ["import JExecution", "namespace " + NAMESPACE]
    intro.extend(Path("JTIntro.lean").read_text().splitlines()[2:14])
    if intro[-1] != "namespace Derives":
        raise ValueError("the intro preamble changed")
    audit = ["import JExecutionIntro"]
    audit.extend(f"#print axioms {NAMESPACE}.{leaf}" for leaf in ("leaf", "one", "two"))
    with open("rules.csv", newline="") as f:
        rows = list(csv.DictReader(f))
    if len({r["constructor"] for r in rows}) != len(rows) or len(rows) != 938:
        raise ValueError("unexpected reference rule set")
    start = 2
    edits = []
    for row in rows:
        name = row["constructor"]
        i = next(i for i in range(start, len(src)) if src[i].startswith("  | " + name + " "))
        out.extend(src[start:i])
        j = i + 1
        while src[j].endswith(" →"):
            j += 1
        original = "\n".join(src[i:j+1])
        clause = fix(name, original)
        if original != clause:
            edits.append([name, row["coq_line"], i+1, len(out)+1,
                          NOTES.get(name, "guard or incoming state (see risks.md)"),
                          sha(original), sha(clause)])
        out.extend(clause.splitlines())
        intro.append(introduction(name, row["family"], clause))
        audit.append(f"#print axioms {NAMESPACE}.Derives.{name}")
        start = j + 1
    if {r[0] for r in edits} != EXPECTED:
        raise ValueError("execution repairs differ from inventory")
    out.extend(src[start:-1])
    end = "end " + NAMESPACE + "\n"
    Path("JExecution.lean").write_text("\n".join(out) + "\n" + end)
    Path("JExecutionIntro.lean").write_text("\n".join(intro) + "\nend Derives\n" + end)
    Path("JExecutionAudit.lean").write_text("\n".join(audit) + "\n")
    # Every introduction is also available with the same explicit interface
    # of pending subderivations. Only the proof carrier changes here.
    open_lines = ["import JComposition", "namespace " + NAMESPACE + ".Open",
                  "variable {need : Needs}"]
    for line in intro[2:]:
        if line != "namespace Derives":
            open_lines.append(line.replace("Derives cfg ", "Open cfg need "))
    Path("JOpenIntro.lean").write_text("\n".join(open_lines) + "\nend " + NAMESPACE + ".Open\n")
    names = [line.split()[-1].split(".")[-1] for line in audit[1:]]
    Path("JOpenAudit.lean").write_text("import JOpenIntro\n" + "".join(
        f"#print axioms {NAMESPACE}.Open.{name}\n" for name in names))
    with open("repairs.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["constructor", "coq_line", "reference", "execution", "change",
                    "reference_sha256", "execution_sha256"])
        w.writerows(edits)
    print("execution rules", len(rows), "separate repairs", len(edits))


if __name__ == "__main__":
    generate()
