"""Isolated controls for the JRules → JTyped structural comparison."""

from collections import Counter
from pathlib import Path
import re
import tempfile

if __package__:
    from .audit_typed import compare_typed
else:
    from audit_typed import compare_typed


def replace_once(text, before, after):
    if before not in text:
        raise ValueError(f"missing fixture text {before!r}")
    return text.replace(before, after, 1)


def mutate_rule(text, name, before, after):
    start = text.index("  | " + name + " ")
    stop = text.index("\n  | ", start)
    return text[:start] + replace_once(text[start:stop], before, after) + text[stop:]


# These changes affect distinct declarations so they can be checked together.
CASES = {
    "red_javascript_intro": ("F.javascript_1_2 v5 v3", "F.javascript_1_2 v4 v3"),
    "red_prog_abort": ("(¬ (holds (F.abort_intercepted_prog_1 v2)))", "(holds (F.abort_intercepted_prog_1 v2))"),
    "red_javascript_intro_1": ("[(.prog v1 v2 v3 v4)]", "[(.prog v0 v2 v3 v4)]"),
    "red_prog_nil": ("E .t_state", "E .t_value"),
    "red_prog_cons": ("(.prog v0 v1 (F.prog_intro_2 v2 v4) v5), ", ""),
    "red_prog_1_stat": ("(.stat v1 v2 v3 v5), (.prog v1 v2 (F.prog_2_2 v4 v5) v6)",
                        "(.prog v1 v2 (F.prog_2_2 v4 v5) v6), (.stat v1 v2 v3 v5)"),
    "red_stat_block_cons": ("F.sym41", "F.alt3"),
    "red_expr_array_1": ("(local0 : E .t_expr)", "(local0 : E .t_stat)"),
    "red_expr_array_3_none": ("F.Some_1 local0", "F.Some_1 local1"),
    "red_expr_shift_op": ("F.alt1", "F.alt0"),
    "red_expr_puremath_op_1": ("F.apply_3", "F.alt2"),
    "red_expr_bitwise_op_2": ("F.alt2", "F.apply_3"),
    "red_spec_make_arg_getter": ("F.alt3", "F.sym41"),
    "red_expr_inequality_op_2": ("(α := E .t_prim)", "(α := E .t_value)"),
    "red_spec_env_record_implicit_this_value_1_object": ("(α := E .t_value) ", ""),
    "red_spec_object_define_own_prop_3_undef_true": ("E .t_attributes)", "E .t_descriptor)"),
    "red_spec_call_global_eval_1_string_parse": ("parses cfg v0 v1 v2", "holds (F.parse_3 v0 v1 v2)"),
    "red_spec_call_global_eval_1_string_not_parse": ("= some none", "= none"),
    "red_spec_abort": ("abnormal α v4", "abnormal α v1"),
    "red_spec_error_spec": ("E (.reply α)", "E (.reply .t_value)"),
    "red_spec_call_object_define_props_4": ("E (.reply .t_descriptor)", "E (.reply .t_attributes)"),
    "red_spec_call_object_define_props_5": ("F.sym42 v7 v3", "F.sym42 v7 v4"),
    "red_spec_call_object_define_props_6_cons": ("F.spec_object_define_own_prop_4 v2 v3 v4",
                                                "F.spec_object_define_own_prop_4 v2 v3 (F.descriptor_of_attributes_1 v4)"),
    "red_spec_function_apply_get_args_3": ("E (.seq .t_value)", "E .t_object_loc"),
    "red_spec_function_apply_get_args_false": ("(a := .t_value)", "(a := .t_int)"),
    "red_spec_construct_string_2": ("show E .t_value", "show E .t_string"),
}


def main():
    here = Path(__file__).resolve().parent
    baseline = compare_typed()
    counts = Counter(row["typed_status"] for row in baseline.values())
    if counts != {"structured": 921, "transformed": 17}:
        raise ValueError(f"unexpected reference counts {counts}")
    calls = sum(int(re.search(r" F=(\d+)", row["typed_evidence"])[1]) for row in baseline.values())
    if calls != 4833:
        raise ValueError(f"unexpected F application count {calls}")
    files = {key: (here / (stem + ".lean")).read_text(encoding="utf-8")
             for key, stem in {"legacy": "JRules", "typed": "JTyped",
                               "functions": "JFunctions", "types": "JTypes"}.items()}
    with tempfile.TemporaryDirectory() as directory:
        def probe(key, content):
            path = Path(directory) / (key + ".lean")
            path.write_text(content, encoding="utf-8")
            return compare_typed(**{key: path})

        changed = files["typed"]
        for name, (before, after) in CASES.items():
            changed = mutate_rule(changed, name, before, after)
        report = probe("typed", changed)
        failed = {name for name, row in report.items() if row["typed_discrepancies"]}
        if failed != CASES.keys():
            raise ValueError(f"unexplained control results {sorted(failed ^ CASES.keys())}")
        if any(report[n]["typed_status"] != "discrepancy"
               for n in ("red_expr_bitwise_op_2", "red_expr_shift_op", "red_stat_block_cons")):
            raise ValueError("overload errors must reach the argument checker")
        changed = mutate_rule(files["legacy"], "red_spec_call_global_eval_1_string_not_parse",
                              "v0.val, v1.val, local0.val", "v0.val, v1.val, v1.val")
        if probe("legacy", changed)["red_spec_call_global_eval_1_string_not_parse"]["typed_status"] != "discrepancy":
            raise ValueError("an unrelated quantified guard was admitted as parse failure")
        bad_modules = [
            ("typed", "red_prog_abort ", "red_program_abort "),
            ("typed", "red_prog_abort ", "red_prog_nil "),
            ("types", 'Sign0 "%Z" [.t_int]', 'Sign0 "%Z" [.t_value]'),
            ("functions", '"%Z" [x0.val]', '"different" [x0.val]'),
            ("functions", '"+" [x0.val, x1.val]', '"+" [x1.val, x0.val]'),
            ("functions", ".group0 .sym36", ".group1 .sym36"),
            ("functions", "⟨F.value_object_1⟩", "⟨F.value_prim_1⟩"),
            ("functions", "parseEntry cfg x.val b.val", "parseEntry cfg b.val x.val"),
        ]
        for key, before, after in bad_modules:
            try:
                probe(key, replace_once(files[key], before, after))
            except ValueError:
                continue
            raise ValueError(f"undetected change in {key}: {after}")
        renamed = mutate_rule(files["typed"], "red_prog_nil", "(v0 : E .t_state)", "(st : E .t_state)")
        renamed = mutate_rule(renamed, "red_prog_nil", ".prog v0 v1", ".prog st v1")
        renamed = mutate_rule(renamed, "red_prog_nil", "F.out_ter_2 v0", "F.out_ter_2 st")
        if probe("typed", renamed)["red_prog_nil"] != baseline["red_prog_nil"]:
            raise ValueError("unexpected sensitivity to a consistent binder renaming")
    print(f"{len(baseline)} rules, {calls} F applications, "
          f"{len(CASES) + len(bad_modules) + 2} typed controls passed")


if __name__ == "__main__":
    main()
