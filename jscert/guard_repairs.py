"""Checked edits to the *execution* relation only. Keep JTyped intact.

The literals on the left are guards from the pinned constructors. Refuse
to perform a rewrite if its context has changed. Binder indices belong to
the original clause and do not need renumbering after deletion.
"""
from typing import NamedTuple


class Edit(NamedTuple):
    at: str
    old: tuple
    new: tuple
    remove: str = ""


def _length(index, value, valid, at):
    op = "=" if valid else "≠"
    answer = "true" if valid else "false"
    return Edit(at, (f"((F.JsNumber_of_int_1 {index}) {op} {value})",),
                (f"(Guard.lengthMatch {index}.val {value}.val = some {answer})",))


# All indices refer to JsPrettyRules.v, commit 891828c1.
_SHRINK = "(holds (F.sym48 v3 v4))"  # newLen < oldLen
_LENGTH = "F.spec_object_define_own_prop_array_3d_e_"
_RESIZE = "F.spec_object_define_own_prop_array_3f_g_"
_SINGLE = "F.spec_call_array_new_single_3_"
_CREATE = "F.spec_call_object_create_1_"

_EDITS = {
    # L534. Do not silently turn a break, return or throw into a normal value.
    "red_stat_switch_nodefault_6_normal": Edit(
        "F.stat_switch_nodefault_6_", (),
        ("((F.res_type_1 v3) = (F.restype_normal_0))",)),
    # L2015. Generic descriptors preserve the kind, even for data properties.
    "red_spec_object_define_own_prop_5_a": Edit(
        "F.spec_object_define_own_prop_5_",
        ("((F.attributes_is_data_1 v4) ≠ (F.descriptor_is_data_1 v5))",),
        ("(Guard.changesKind v4.val v5.val = true)",)),
    # L2189–2199. Numeric equality must accept -0 just like +0.
    "red_spec_object_define_own_prop_array_3d": _length("v4", "v5", False, _LENGTH),
    "red_spec_object_define_own_prop_array_3e": _length("v4", "v5", True, _LENGTH),
    # L2208–2218. Only shrinking consults the writable bit at step 3g.
    "red_spec_object_define_own_prop_array_3g": Edit(
        _RESIZE, ("(¬ (holds (F.attributes_data_writable_1 v7)))",),
        (_SHRINK, "((F.attributes_data_writable_1 v7) = (F.false_0))")),
    "red_spec_object_define_own_prop_array_3g_to_h": Edit(
        _RESIZE, (), (_SHRINK,)),
    # L3433–3442. Test the prototype before allocating the object.
    "red_spec_call_object_object_create_1_not_object": Edit(
        _CREATE, ("((F.type_of_1 v2) ≠ (F.type_object_0))",
                  "((F.type_of_1 v2) ≠ (F.type_null_0))"),
        ("(Guard.prototype v2.val = some false)",)),
    "red_spec_call_object_object_create_1_object": Edit(
        _CREATE, (), ("(Guard.prototype v2.val = some true)",)),
    # L3974. Being different from one object does not imply a primitive.
    "red_spec_function_apply_3": Edit(
        "F.spec_function_proto_apply_",
        ("((v4 ≠ (F.null_0)) ∧ ((v4 ≠ (F.undef_0)) ∧ (v4 ≠ (F.value_object_1 v5))))",),
        ("(Guard.badArgArray v4.val = true)",), "v5 : E .t_object_loc"),
    # L4173,4185,4194. Classify the actual argument, then compare numerically.
    "red_spec_call_array_new_single_not_prim_number": Edit(
        "F.spec_call_array_new_single_2_",
        ("(v5 ≠ (F.value_prim_1 (F.prim_number_1 v6)))",),
        ("(Guard.singleItem v5.val = true)",), "v6 : E .t_number"),
    "red_spec_call_array_new_single_number_correct": _length("v5", "v4", True, _SINGLE),
    "red_spec_call_array_new_single_number_incorrect": _length("v5", "v4", False, _SINGLE),
}
# L2831,4268,4274. No execution or allocation precedes the first child.
# The old clauses quantified a fresh, entirely unrelated starting heap.
_THREAD = {
    "red_spec_binding_inst_8": ("v2", 1),
    "red_spec_call_array_proto_join_3_undef": ("v1", 2),
    "red_spec_call_array_proto_join_3_other": ("v1", 2),
}
FIXES = frozenset(_EDITS) | frozenset(_THREAD)


def _thread(name, clause):
    old, count = _THREAD[name]
    tag = f"(.expr {old} "
    binder = f" ({old} : E .t_state)"
    if not (clause.startswith(f"  | {name} (v0 : E .t_state)")
            and " cfg (.expr v0 " in clause and clause.count(tag) == count
            and clause.count(binder) == 1):
        raise ValueError(f"{name}: changed state threading")
    return clause.replace(binder, "").replace(tag, "(.expr v0 ")


def _premise(p):
    return f"      {p} →"


def fix(name: str, clause: str) -> str:
    if name in _THREAD:
        return _thread(name, clause)
    edit = _EDITS.get(name)
    if edit is None:
        return clause
    lines = clause.split("\n")
    if not (lines[0].startswith(f"  | {name} (") and edit.at in lines[-1]
            and lines[1:1+len(edit.old)] == list(map(_premise, edit.old))):
        raise ValueError(f"{name}: changed constructor or premises")
    lines[1:1+len(edit.old)] = map(_premise, edit.new)
    if edit.remove:
        binder = f" ({edit.remove})"
        if lines[0].count(binder) != 1:
            raise ValueError(f"{name}: expected {binder}")
        lines[0] = lines[0].replace(binder, "")
    return "\n".join(lines)
