"""Controls for audit_coq.py. Run python3 -B test_coq.py /path/to/jscert."""
from collections import Counter
from pathlib import Path
import json
import sys
import tempfile

if __package__:
    from .audit_coq import compare
else:
    from audit_coq import compare

def main():
    here = Path(__file__).resolve().parent
    source = Path(sys.argv[1] if len(sys.argv) > 1 else here.parent / "target/dev/port-coq").resolve()
    if (source / "coq").exists():
        source = source / "coq"
    legacy = here / "JRules.lean"
    raw, lean = (source / "JsPrettyRules.v").read_text(), legacy.read_text()
    baseline = compare(source)
    json.dumps(baseline)
    if not (len(baseline) == 938 and
            Counter(row["status"] for row in baseline.values()) == {"structured": 935, "discrepancy": 3} and
            Counter("".join(row["premise_order"] for row in baseline.values())) == {"S": 615, "J": 1020} and
            len([s for row in baseline.values() for s in row["reply_indices"] if s["answer"]]) == 272):
        raise ValueError("unexpected baseline")
    print("938 constructors, 1635 premises, 272 response indices")
    for name, row in baseline.items():
        if row["status"] != "structured" or set(row["risk_flags"]) & {"reply-index-differs", "narrower-than-use"}:
            print(row["evidence"])

    def rewrite(content, old, new):
        if old not in content:
            raise ValueError(f"missing mutation target {old!r}")
        return content.replace(old, new, 1)

    intro = "red_javascript_intro"
    abort = "red_prog_abort"
    call = "red_javascript_intro_1"
    first = '(v0.val = (m.op "state_initial" [])) →'
    second = '(v3.val = (m.op "add_infos_prog" [(m.op "strictness_false" []), v2.val])) →'
    a = '(.expr v0.val v1.val (m.op "spec_binding_inst" [(m.op "codetype_global" []), (m.op "None" []), v3.val, (m.op "nil" [])]) v5.val)'
    b = '(.prog v0.val v1.val (m.op "javascript_1" [v5.val, v3.val]) v4.val)'
    controls = [
        ("lean", intro, "red_other_intro", "!inventory"),
        ("lean", intro, abort, "!duplicate"),
        ("lean", "v3.val, (m.op \"nil\" [])", "v2.val, (m.op \"nil\" [])", intro),
        ("lean", 'm.op "javascript_1"', 'm.op "javascript_2"', intro),
        ("lean", a + ", " + b, b + ", " + a, intro),
        ("lean", a + ", " + b, b, intro),
        ("lean", first + "\n      " + second, second + "\n      " + first, intro),
        ("lean", first, "", intro),
        ("lean", first, "(v0.val ≠ (m.op \"state_initial\" [])) →", intro),
        ("lean", "(¬ (m.holds (m.op \"abort_intercepted_prog\" [v2.val])))", "(m.holds (m.op \"abort_intercepted_prog\" [v2.val]))", abort),
        ("lean", "(.prog v1.val v2.val v3.val v4.val)", "(.prog v0.val v2.val v3.val v4.val)", call),
        ("lean", "(v0 : B m \"state\")", "(v0 : B m \"value\")", intro),
        ("lean", "(v0 : B m \"state\")", "(none : B m \"state\")", intro),
        ("lean", "(local0 : B m \"expr\")", "(local0 : B m \"value\")", "red_expr_array_1"),
        ("lean", "(m.op \"Some\" [local0.val])", "(m.op \"Some\" [local1.val])", "red_expr_array_1"),
        ("lean", "(m.op \"parse\" [v0.val, v1.val, local0.val])", "(m.op \"parse\" [v0.val, v1.val, v0.val])", "red_spec_call_global_eval_1_string_not_parse"),
        ("coq", "red_prog S' C p o ->", "red_prog S C p o ->", call),
        ("coq", "S = state_initial ->", "S = state_initial -> (* nested (* comment *) *)", None),
        ("coq", "S = state_initial ->", "S = state_initial -> S = state_initial ->", intro),
        ("coq", "abort o ->", "", abort),
        ("coq", "abort o ->", "abort o -> ~ abort o ->", abort),
        ("coq", "v::args' => (v,args')", "v::args' => (v,args)", "red_spec_binding_inst_formal_params_non_empty"),
        ("coq", "spec_binding_inst codetype_global None p' nil", "spec_binding_inst codetype_global None p nil", intro),
        ("coq", "spec_binding_inst codetype_global None p' nil", "spec_binding_inst codetype_global p' None nil", intro),
        ("coq", "red_javascript p o\n", "red_javascript p o1\n", intro),
        ("coq", "p' o o1,", "p' o1 o,", intro),
        ("coq", "forall p, ~ parse s b p", "forall pp, ~ parse s b pp", None),
        ("coq", "red_prog S' C p o ->", "red_prog S' C p o -> red_prog S' C p o ->", call),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        directory = tmp / "coq"
        directory.mkdir()
        for dep in ["JsSyntax", "JsPrettyInterm", "JsNumber", "JsCommon", "JsPreliminary", "Shared"]:
            (directory / f"{dep}.v").write_bytes((source / f"{dep}.v").read_bytes())
        for i, (side, old, new, want) in enumerate(controls, 1):
            (directory / "JsPrettyRules.v").write_text(raw if side == "lean" else rewrite(raw, old, new))
            path = tmp / "JRules.lean"
            path.write_text(lean if side == "coq" else rewrite(lean, old, new))
            try:
                report = compare(tmp, path)
            except ValueError as e:
                if not (want and want.startswith("!") and want[1:] in str(e)):
                    raise
            else:
                changes = [k for k, v in report.items() if v['status'] != baseline[k]['status']]
                if want is None:
                    if changes or any(report[k]['coq_tree'] != baseline[k]['coq_tree'] for k in report):
                        raise ValueError(f"{i}: expected shape preservation, got {changes}")
                elif changes != [want]:
                    raise ValueError(f"{i}: expected {want}, got {changes}")
                elif "abort o -> ~ abort o" in new and "contradictory-guard" not in report[want]["risk_flags"]:
                    raise ValueError("contradictory guard not reported")
    print(f"{len(controls)} independent mutation controls passed")


if __name__ == '__main__':
    main()
