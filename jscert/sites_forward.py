"""Rules that preserve a representation across an actual computation.

The rule name determines the declaration in JSiteClosure. "r" requests the
representation of an argument and "c" asks only for its cleanliness. There
is no converse rule: neither equality of normalized outputs nor a clean
result alone establishes the representations of the inputs.
"""

import calls


RULES = {
    "sym44": ("zeroRep", ""),
    "sym45": ("oneRep", ""),
    "sym46": ("maxWordRep", ""),
    "true_0": ("yesRep", ""),
    "false_0": ("noRep", ""),
    "undef_0": ("undefRep", ""),
    "prim_undef_0": ("emptyPrim", ""),
    "prim_null_0": ("nullPrim", ""),
    "sym36": ("keepInt", "r"),
    "sym37": ("keepText", "r"),
    "sym40": ("plusRep", "rr"),
    "sym43": ("minusRep", "rr"),
    "JsNumber_of_int_1": ("numberOfInt", "r"),
    "JsNumber_int32_bitwise_not_1": ("complement", "r"),
    "length_1": ("widthRep", "c"),
    "String_length_1": ("sizeRep", "r"),
    "alt3": ("joinRep", "rr"),
    "prim_bool_1": ("primBool", "r"),
    "prim_number_1": ("primNumber", "r"),
    "prim_string_1": ("primText", "r"),
    "value_prim_1": ("primValue", "r"),
    "value_object_1": ("locValue", "r"),
    "attributes_data_intro_4": ("dataIntro", "rccc"),
    "attributes_data_intro_all_true_1": ("dataFresh", "r"),
    "attributes_data_intro_constant_1": ("dataConstant", "r"),
    "attributes_data_of_1": ("dataField", "r"),
    "attributes_accessor_of_1": ("accessorField", "r"),
    "descriptor_of_attributes_1": ("description", "r"),
    "object_new_2": ("newRep", "cc"),
    "object_with_get_own_property_2": ("ownGetterRep", "rc"),
    "object_with_get_2": ("getRep", "rc"),
    "object_set_proto_2": ("prototypeRep", "rc"),
    "object_set_extensible_2": ("extensibleRep", "rc"),
    "object_set_class_2": ("classRep", "rc"),
    "object_with_invokation_4": ("invokableRep", "rccc"),
    "object_with_details_8": ("detailsRep", "rccccccc"),
}


class Closure:
    def __init__(self):
        self.literals = {
            row["symbol"]: f"r{i}" for i, row in enumerate(calls.table("operations.csv"))
            if row["arity"] == "0" and row["route"] == "text"
        }

    def prove(self, expr, solver):
        fn = expr.fn
        if not fn:
            return
        entry = solver.totals[fn]
        if entry["route"] == "text":
            if clean := solver.known.get(expr.text):
                route = self.literals[entry["symbol"]]
                yield f"(literalRep {route} {clean.proof})", [clean]
            return
        if fn == "attributes_accessor_of_1" and expr.children[0].fn == "attributes_accessor_intro_4":
            x, y, e, c = expr.children[0].children
            if x.text == y.text and e.fn == c.fn == "false_0":
                for a, b, eq in solver.equalities:
                    if a.text == x.text and b.text == (
                            "(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_throw_type_error_0)))"):
                        yield f"(strictField {x.text} {eq.proof})", [eq]
        if fn not in RULES:
            return
        name, selectors = RULES[fn]
        witnesses = []
        for arg, evidence in zip(expr.children, selectors, strict=True):
            table = solver.representations if evidence == "r" else solver.known
            if arg.text not in table:
                return
            witnesses.append(table[arg.text])
        terms = [name, *(arg.text for arg in expr.children), *(w.proof for w in witnesses)]
        yield "(" + " ".join(terms) + ")", witnesses


# The apply overloads have different proof obligations despite sharing a
# helper name. Each witness below requires all arguments to be clean.
APPLICATIONS = {
    "apply_2": "numericUnary",
    "apply_3": "numericBinary",
    "alt2": "integerBinary",
    "alt0": "convertRequest",
    "alt1": "intRequest",
}

CLEAN_ARGS = {
    "object_proto__1": "Stored.readPrototype",
    "object_class__1": "Stored.readClass",
    "object_extensible__1": "Stored.readExtensible",
    "object_prim_value__1": "Stored.readPrimitive",
    "object_get_own_prop__1": "Stored.readOwn",
    "prog_vardecl_1": "Stored.readVariables",
    "string_of_propname_1": "Stored.readProperty",
    "Forall_2": "Stored.checkAll",
    **APPLICATIONS,
    "prealloc_native_error_1": "Stored.safeError",
    "prealloc_native_error_proto_1": "Stored.safeErrorProto",
    "env_record_write_decl_env_5": "Stored.safeDeclare",
    "prog_intro_strictness_1": "Stored.readStrict",
    "prog_funcdecl_1": "Stored.readFunctions",
    "funcbody_prog_1": "Stored.readProgram",
    "funcbody_is_strict_1": "Stored.readBodyStrict",
    "funcdecl_name_1": "Stored.readName",
    "funcdecl_parameters_1": "Stored.readParams",
    "funcdecl_body_1": "Stored.readBody",
    "convert_literal_to_prim_1": "Stored.readLiteral",
}

def typed_rule(expr):
    if expr.fn == "descriptor_intro_6" and len(expr.children) == 6:
        field, *rest = expr.children
        if field.fn == "Some_1" and len(field.children) == 1 and all(x.fn == "None_0" for x in rest):
            return "onlyValue", field.children
    if expr.fn == "unsome_default_2" and tuple(expr.types) in {(".t_bool",), (".t_preftype",)}:
        return "Stored.someDefault rfl", expr.children
    if expr.fn == "LibList_append_2" and tuple(expr.types) == (".t_value",):
        return "Stored.appendValues", expr.children
    if expr.fn == "attributes_accessor_intro_4":
        g, s, e, c = expr.children
        if g.fn == s.fn == "value_object_1":
            return "Stored.installAccessors", [g.children[0], s.children[0], e, c]
    if name := CLEAN_ARGS.get(expr.fn):
        return name, expr.children
    return None


# Each listed theorem takes a typed term and *independent* evidence that
# it is clean. No representation can be manufactured from typing alone.
TYPED = {
    ".t_string": "stringFits",
    ".t_prim": "primitiveFits",
    ".t_value": "valueFits",
    ".t_bool": "boolFits",
    ".t_state": "stateFits",
    ".t_object": "objectFits",
    ".t_execution_ctx": "contextFits",
    ".t_object_loc": "locationFits",
    ".t_prealloc": "preFits",
    ".t_int": "integerFits",
    ".t_number": "numberFits",
    ".t_descriptor": "fieldsFits",
    ".t_ref": "refFits",
    ".t_res": "resFits",
    ".t_attributes": "attrFits",
    ".t_attributes_data": "dataFits",
    ".t_attributes_accessor": "accessorFits",
}


# Only the intermediate requests that use the prior normal payload as
# the Boolean operand. Neither an arbitrary result nor an empty normal
# result can supply that premise.
DESCRIPTOR_ROUTES = {
    "spec_to_descriptor_1c_3": "r868",
    "spec_to_descriptor_2c_3": "r871",
    "spec_to_descriptor_4c_3": "r877",
}


def descriptor_payload(code):
    route = DESCRIPTOR_ROUTES.get(code.fn)
    if not route or len(code.children) != 3:
        return None
    out, obj, desc = code.children
    if out.fn != "out_ter_2" or len(out.children) != 2:
        return None
    heap, normal = out.children
    if normal.fn != "res_normal_1" or len(normal.children) != 1:
        return None
    payload, = normal.children
    if payload.fn != "resvalue_value_1" or len(payload.children) != 1:
        return None
    value, = payload.children
    return route, heap, value, obj, desc


def branch_outputs(guard):
    """After a full disjunction, only feed back conclusions common to both arms.

    Check the exact resolved shape and repeated names, including the binder
    in each existential. The witness itself does not escape the branch.
    """
    if guard.kind != "∨":
        return None
    _, alternate = guard.children
    if alternate.kind == "=" and alternate.children[1].fn == "sym47":
        xs, pair = alternate.children
        x, rest = pair.children
        if guard.text == (
                f"((({xs.text} = (F.nil_0)) ∧ (({x.text} = (F.undef_0)) ∧ ({rest.text} = (F.nil_0))))"
                f" ∨ ({xs.text} = (F.sym47 {x.text} {rest.text})))"):
            return "formalBinding", xs, (x, rest)
    if alternate.kind == "∃" and alternate.children[0].kind == "∧":
        left, right = alternate.children[0].children
        if left.kind == right.kind == "=":
            old, new = left.children[0], right.children[0]
            if guard.text == (
                    f"((∃ (local0 : E .t_attributes_data), (({old.text} = (F.attributes_data_of_1 local0)) ∧ "
                    f"({new.text} = (F.attributes_data_of_1 (choose (holds (F.attributes_data_writable_1 local0)) "
                    "(F.attributes_data_with_writable_2 local0 (F.false_0)) local0))))) ∨ "
                    f"(∃ (local0 : E .t_attributes_accessor), (({old.text} = (F.attributes_accessor_of_1 local0)) ∧ "
                    f"({new.text} = (F.attributes_accessor_of_1 local0)))))"):
                return "freezeFields", old, (new,)
    return None
