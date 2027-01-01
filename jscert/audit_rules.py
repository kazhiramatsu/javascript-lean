"""Join the independent source, type, theorem and runtime audits by rule.

Structural comparison deliberately does not imply semantic equivalence.
Keep findings about the pinned source visible after an execution repair.
"""
from collections import Counter
import csv
import json
from pathlib import Path
import sys

import audit_coq
import audit_typed
import audit_risks
import calls
import repair


SOURCE_DIFFS = {
    "red_spec_object_define_own_prop_array_3_3a":
        "L2170 duplicate o. The first binder is shadowed and unused. "
        "One shared output is retained. No equivalence proof.",
    "red_spec_call_object_define_props_5":
        "L3526 xAs++(x,A)::nil. The raw tree groups ++ first. "
        "JTyped appends one pair. See descriptor reply type at L3520.",
    "red_spec_function_apply_get_args_3":
        "L5250 lv is the tail of v :: lv. JTyped uses list value where "
        "the heuristic raw translation used object_loc.",
}
DESIGN_REVIEWS = {
    "red_spec_binding_inst_arg_obj_1_not_strict":
        "L2751 largs narrowed to object_loc on the arguments-object path.",
    "red_spec_call_object_define_props_4":
        "L3520 attributes vs descriptor answer type. JTyped consistently uses descriptor. "
        "JExecution additionally connects the continuation result.",
    "red_spec_build_error_2":
        "L4664 smsg narrowed to string after string conversion.",
}
COQ_SHA = "891828c11308350836cdb8e832e4d00ed3019d9c"


def require(test, message):
    if not test:
        raise ValueError(message)


def table(file, key="constructor"):
    with open(file, encoding="utf-8-sig", newline="") as f:
        rows = list(csv.DictReader(f))
    index = {row[key]: row for row in rows}
    require(len(rows) == len(index) and "" not in index, f"{file}: duplicate or empty id")
    return index


def details(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def check_locations(raw, typed, reviewed, source):
    require(len(raw) == 938, "missing rule")
    require(list(raw) == list(typed) == list(reviewed) == list(source),
            "rule inventory or order differs")
    text = {unit: Path(unit + ".lean").read_text().splitlines()
            for unit in ("JRules", "JIntro", "JTyped", "JTIntro")}
    for name, row in raw.items():
        coq, t, doc = source[name], typed[name], reviewed[name]
        line = row["coq_line"]
        require(str(coq["coq_line"]) == line == t["coq_line"], name + ": Coq line")
        require(doc["coq_url"] == f"https://github.com/jscert/jscert/blob/{COQ_SHA}/coq/JsPrettyRules.v#L{line}",
                name + ": origin")
        require(row["family"] == coq["family"] and row["lean"] == coq["family"] + "." + name,
                name + ": family")
        require("red_" + coq["judgment"] == row["judgement"] == t["judgement"] == doc["judgment"],
                name + ": judgment")
        require(str(coq["lean_line"]) == row["lean_line"] == doc["family_line"], name + ": rule line")
        for unit, position, prefix in (
            ("JRules", row["lean_line"], "  | "), ("JIntro", doc["intro_line"], "theorem "),
            ("JTyped", t["lean_line"], "  | "), ("JTIntro", t["intro_line"], "theorem "),
        ):
            require(text[unit][int(position)-1].startswith(prefix + name + " "), name + ": " + unit)
        premises = row["premise_order"].split(";") if row["premise_order"] else []
        mask = "".join("S" if p == "guard" else "J" for p in premises)
        require(doc["premise_order"] == row["premise_order"] and mask == coq["premise_order"]
                and len(mask) == int(row["premises"]) and mask.count("S") == int(row["guards"])
                and row["guards"] == t["guards"] and mask.count("J") == int(t["children"]),
                name + ": premise order")
        require(doc["compiled"] == "yes" and doc["coq_equivalence"] == "unchecked",
                name + ": audit label")


def audit(root):
    raw = table("rules.csv")
    typed = table("typed-rules.csv")
    review = table("review.csv", "rule")
    source = audit_coq.compare(root)
    mapped = audit_typed.compare_typed()
    risks = audit_risks.inspect_rules()
    fixed = table("repairs.csv")
    check_locations(raw, typed, review, source)
    require(raw.keys() == mapped.keys() == risks.keys(), "typed audit inventory")
    require(set(fixed) == repair.EXPECTED, "repair inventory")
    require({k for k, v in risks.items() if v["risk_status"] == "defect"} == set(fixed),
            "correction and defect sets must agree")
    require({k for k, v in source.items() if v["status"] != "structured"} == set(SOURCE_DIFFS),
            "unexpected source discrepancies")
    require({k for k, v in source.items()
             if {"narrower-than-use", "reply-index-differs"}.intersection(v["risk_flags"])}
            == set(DESIGN_REVIEWS), "unexpected answer or binder types")
    results = []
    for k, row in raw.items():
        c, t, r = source[k], mapped[k], risks[k]
        require(c["status"] in ("structured", "discrepancy"), k + ": unparsed")
        require(t["typed_status"] in ("structured", "transformed") and not t["typed_discrepancies"],
                k + ": unresolved typed discrepancy")
        flags = set(c["risk_flags"]) | set(r["risk_flags"].split(";"))
        labels = [c["status"], t["typed_status"], r["risk_status"]]
        adjustment = fixed.get(k, {})
        results.append(dict(
            constructor=k, coq_line=c["coq_line"], coq_url=review[k]["coq_url"],
            judgment=c["judgment"], family=row["family"], lean=row["lean"],
            typed_line=typed[k]["lean_line"], typed_intro_line=typed[k]["intro_line"],
            premise_order=row["premise_order"], source_premises=details(c["premise_lines"]),
            assessment="/".join(labels), method="Coq/Lean trees, signatures, introduction statements and terms, local risk scan",
            discrepancies=" | ".join(c["discrepancies"] + t["typed_discrepancies"]),
            source_note=SOURCE_DIFFS.get(k, DESIGN_REVIEWS.get(k, "")),
            flags=";".join(sorted(flags - {""})), assumption_check=r["assumption_check"],
            source_evidence=c["evidence"], bindings=details(c["bindings"]),
            local_bindings=details(c["local_bindings"]), answer_types=details(c["reply_indices"]),
            typed_evidence=t["typed_evidence"], risk_evidence=r["risk_evidence"],
            execution_line=adjustment.get("execution", ""), change=adjustment.get("change", ""),
            coq_equivalence="unchecked"))
    return results


def execution_sites():
    rows = calls.scan(Path("JExecution.lean"))
    require(len({r["constructor"] for r in rows}) == 938, "missing execution sites")
    return rows


if __name__ == "__main__":
    rows = audit(Path(sys.argv[1]))
    calls.save("audit-rules.csv", rows)
    active = execution_sites()
    calls.save("execution-calls.csv", active)
    print("source review", len(rows), Counter(row["assessment"] for row in rows))
    print("execution calls", len(active), Counter(r["domain"] for r in active))
