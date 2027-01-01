"""Operation-level ES5 payload transfer across the concrete JSCert encoding."""
from pathlib import Path
import re
import calls

# Each equation is checked by reduction of the named compute operation.
# x0...xn are typed values and h0...hn witness the corresponding domains.
FORWARD = {
    "state_initial_0": ("initial", "initial_free"),
    "env_loc_global_env_record_0": ("globalEnv", "trivial"),
    "execution_ctx_initial_1": ('ctx rootLex rootLex (pre "prealloc_global") x0.val',
                                'node ⟨(by trivial),(by trivial),(show Free (loc 21) from trivial),h0,trivial⟩'),
    "execution_ctx_intro_same_3": ("ctx x0.val x0.val x1.val x2.val", "node ⟨h0,h0,h1,h2,trivial⟩"),
    "execution_ctx_with_lex_2": ("x0.val.replaceAt 0 x1.val", "h0.change 0 h1"),
    "execution_ctx_with_lex_same_2": ("(x0.val.replaceAt 0 x1.val).replaceAt 1 x1.val", "(h0.change 0 h1).change 1 h1"),
    "spec_identifier_resolution_2": ('.node "spec_lexical_env_get_identifier_ref" [x0.val.atN 0,x1.val,x0.val.atN 3]',
                                     'node ⟨h0.part 0,h1,h0.part 3,trivial⟩'),
    "spec_to_primitive_auto_1": ('.node "spec_to_primitive" [x0.val,absent]', 'node ⟨h0,trivial,trivial⟩'),
    "ref_create_env_loc_3": ('.node "ref" [.node "ref_base_type_env_loc" [x0.val],x1.val,x2.val]',
                             'node ⟨node ⟨h0,trivial⟩,h1,h2,trivial⟩'),
    "ref_create_value_3": ('.node "ref" [.node "ref_base_type_value" [x0.val],x1.val,x2.val]',
                           'node ⟨node ⟨h0,trivial⟩,h1,h2,trivial⟩'),
    "lexical_env_alloc_decl_2": ("allocEnv x0.val x1.val (envDecl nilV)", "h0.allocEnv h1 (by trivial)"),
    "lexical_env_alloc_object_4": ("allocEnv x0.val x1.val (envObj x2.val x3.val)",
                                   "h0.allocEnv h1 (node ⟨h2,h3,trivial⟩)"),
    "env_record_write_3": ("envWrite x0.val x1.val x2.val", "h0.envWrite h1 h2"),
    "env_record_write_decl_env_5": ('''let e := getKey (x0.val.atN 1) x1.val
        if e.tag == "env_record_decl" then envWrite x0.val x1.val
          (envDecl (putKey (e.atN 0) x2.val (pair x3.val x4.val))) else x0.val''', "h0.writeDecl h1 h2 h3 h4"),
    "decl_env_record_rem_2": ("removeKey x0.val x1.val", "h0.remove x1.val"),
    "mutability_of_bool_1": ('atom (if x0.val == yes then "mutability_deletable" else "mutability_nondeletable")', 'trivial'),
    "object_new_2": ("newObject x0.val x1.val", "h1.fresh x0.val"),
    "object_write_3": ("store x0.val x1.val x2.val", "h0.store h1 h2"),
    "object_set_class_2": ("x0.val.replaceAt 1 x1.val", "h0.change 1 h1"),
    "object_set_proto_2": ("modify x0.val fun a => {a with prototype:=if x1.val == nullV then none else x1.val.acc?.join}",
                           "h0.modify (fun _ a => a)"),
    "object_with_primitive_value_2": ('setSlot x0.val "object_prim_value_" (present x1.val)', 'h0.install _ h1.wrap'),
    "object_with_get_2": ('setSlot x0.val "object_get_" x1.val', 'h0.install _ h1'),
    "object_with_get_own_property_2": ('setSlot x0.val "object_get_own_prop_" x1.val', 'h0.install _ h1'),
    "object_for_array_2": ('setSlot x0.val "object_define_own_prop_" x1.val', 'h0.install _ h1'),
    "object_for_args_object_6": ('''setSlots x0.val [
          ("object_parameter_map_",present x1.val),("object_get_",x2.val),
          ("object_get_own_prop_",x3.val),("object_define_own_prop_",x4.val),("object_delete_",x5.val)]''',
          "h0.installAll ⟨h1.wrap,h2,h3,h4,h5,trivial⟩"),
    "object_with_invokation_4": ('''setSlots x0.val [
          ("object_construct_",x1.val),("object_call_",x2.val),("object_has_instance_",x3.val)]''',
          "h0.installAll ⟨h1,h2,h3,trivial⟩"),
    "object_with_details_8": ('''setSlots x0.val [
          ("object_scope_",x1.val),("object_formal_parameters_",x2.val),("object_code_",x3.val),
          ("object_target_function_",x4.val),("object_bound_this_",x5.val),
          ("object_bound_args_",x6.val),("object_parameter_map_",x7.val)]''',
          "h0.installAll ⟨h1,h2,h3,h4,h5,h6,h7,trivial⟩"),
    "type_of_1": ('atom ("type_" ++ x0.val.ty)', 'trivial'),
    "nil_0": ("nilV", "trivial"),
    "sym47": ("ls (x0.val :: x1.val.args)", "node ⟨h0,h1.parts⟩"),
    "sym38": ("ls (x0.val.args ++ [x1.val])", "node (h0.parts.join ⟨h1,trivial⟩)"),
    "unsome_default_2": ("x1.val.orElseV x0.val", "h1.orElseV h0"),
    "out_void_1": ('.node "out_ter" [x0.val,result "normal"]', 'h0.out (by trivial)'),
    "out_ter_2": ('.node "out_ter" [x0.val,Concrete.normal x1.val]', "h0.out (view h1)"),
    "vret_2": ('.node "specret_val" [x0.val,asVal x1.val]', "node ⟨h0,h1.asValue,trivial⟩"),
    "res_empty_0": ('result "normal"', 'Free.result (by trivial) (by trivial)'),
    "res_overwrite_value_if_empty_2": ("if x1.val.atN 1 == emptyRV then x1.val.replaceAt 1 x0.val else x1.val",
                                       "h0.overwrite h1"),
}

for op in "object_set_extensible_2 object_with_extension_2".split():
    FORWARD[op] = ("modify x0.val fun a => {a with extensible:=x1.val == yes}", "h0.modify (fun _ a => a)")
for op in "ret_2 dret_2".split():
    FORWARD[op] = ('.node "specret_val" [x0.val,x1.val]', "node ⟨h0,h1,trivial⟩")
for op in "value_object_1 value_prim_1 resvalue_ref_1 resvalue_value_1".split():
    FORWARD[op] = ("asVal x0.val", "h0.asValue")
for op in "attributes_accessor_of_1 attributes_data_of_1 full_descriptor_some_1".split():
    FORWARD[op] = ("x0.val", "h0")
for op in "break continue".split():
    FORWARD[f"res_{op}_1"] = (f'result "{op}" emptyRV x0.val', 'Free.result (by trivial) h0')
for op in "return throw normal".split():
    FORWARD[f"res_{op}_1"] = (f'result "{op}" x0.val', 'h0.result (by trivial)')
for op in "expr prog stat spec".split():
    FORWARD[f"out_of_ext_{op}_1"] = ("outAt x0.val", "h0.outAt")
for op, i in {
    "ref_base_1": 0, "execution_ctx_lexical_env_1": 0, "execution_ctx_variable_env_1": 1,
    "execution_ctx_this_binding_1": 2, "funcbody_prog_1": 0, "funcdecl_parameters_1": 1,
    "funcdecl_body_1": 2, "res_value_1": 1,
}.items():
    FORWARD[op] = (f"x0.val.atN {i}", f"h0.part {i}")

BACKWARD = {
    "out_ter_2": "uncaught (x:=x0.val) (y:=x1.val)",
    "out_void_1": "unitResult (x:=x0.val)",
    "vret_2": "savedValue (x:=x0.val) (y:=x1.val)",
}
for op in "ret_2 specret_val_2 dret_2".split():
    BACKWARD[op] = 'saved (x:=x0.val) (y:=x1.val) {route} rfl'
for op in "res_normal_1 res_return_1".split():
    BACKWARD[op] = 'resultField (x:=x0.val) {route} "' + op.split('_')[1] + '" rfl'
for op in "resvalue_ref_1 resvalue_value_1 prim_string_1 value_prim_1".split():
    BACKWARD[op] = 'captured (x:=x0.val) {route} rfl'
for op in "attributes_data_of_1 full_descriptor_some_1".split():
    BACKWARD[op] = 'field (x:=x0.val) {route} rfl'


def build(api):
    headers = {}
    for line in Path("JFunctions.lean").read_text().splitlines():
        if m := re.match(r"def (\w+)(.*) : E [^:]+ :=$", line):
            headers[m[1]] = m[2]
    routes = {(r["symbol"], int(r["arity"])): i for i, r in enumerate(calls.table("operations.csv"))}
    totals = {r["function"]: r for r in calls.table("totality.csv")}
    result = [
        'theorem builtSlots {k : String} {xs : List T} {o : T} {fields : List (String × T)}',
        '    (r : route k xs.length = some (k,xs.length,"compute"))',
        '    (eq : compute {} k xs = some (setSlots o fields))',
        '    (h : Free o) (g : Entries fields) : Free (op {} k xs) :=',
        '  produced r eq (Free.installAll h g)', '']

    for backwards, items in ((False, FORWARD), (True, BACKWARD)):
        for f, body in sorted(items.items()):
            h = headers[f]
            n = int(totals[f]["arity"])
            key = totals[f]["symbol"]
            route = f'r{routes[key, n]}'
            args = [f"x{i}" for i in range(n)]
            ty = re.match(r" \{([a-z ]+) : Ty\}", h)
            types = ty[1].split() if ty else []
            val = "(" + " ".join(["@F." + f, *types, *args]) + ").val"
            raw = "[" + ",".join(a + ".val" for a in args) + "]"
            if backwards:
                result.extend([
                    f"theorem expose_{f}{h}",
                    f"    (ok : {val}.ok = true) (p : Free {val}) : FreeList {raw} :=",
                    "  " + body.format(route=f'(k:="{key}") {route}') + " ok p", ""])
            else:
                calls.require(f not in api.REQUIRE_OK, f)
                assumptions = "".join(f" (h{i} : Free x{i}.val)" for i in api.positions(f, n))
                raw_value, proof = body
                if raw_value.startswith("setSlots x0.val "):
                    calls.require(proof.startswith("h0.installAll "), "multi-slot witness mismatch")
                    fields = raw_value.removeprefix("setSlots x0.val ")
                    proof_arg = proof.removeprefix("h0.installAll ")
                    # Resolve the generic setSlots lemma before exposing the
                    # concrete update list to Lean's definitional equality.
                    result.extend([
                        f"theorem make_{f}{h}{assumptions} :",
                        f"    Free {val} :=",
                        f'  builtSlots (k:="{key}") (xs:={raw}) (o:=x0.val)',
                        f'    (fields:={fields}) {route} rfl h0 {proof_arg}', ""])
                    continue
                result.extend([
                    f"theorem make_{f}{h}{assumptions} :",
                    f"    Free {val} :=",
                    f'  produced (k:="{key}") (xs:={raw})',
                    f'    (y:={raw_value}) {route} rfl ({proof})', ""])
    return result
