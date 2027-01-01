import JSitePlainLists

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem builtSlots {k : String} {xs : List T} {o : T} {fields : List (String × T)}
    (r : route k xs.length = some (k,xs.length,"compute"))
    (eq : compute {} k xs = some (setSlots o fields))
    (h : Free o) (g : Entries fields) : Free (op {} k xs) :=
  produced r eq (Free.installAll h g)

theorem make_attributes_accessor_of_1 (x0 : E .t_attributes_accessor) (h0 : Free x0.val) :
    Free (@F.attributes_accessor_of_1 x0).val :=
  produced (k:="attributes_accessor_of") (xs:=[x0.val])
    (y:=x0.val) r89 rfl (h0)

theorem make_attributes_data_of_1 (x0 : E .t_attributes_data) (h0 : Free x0.val) :
    Free (@F.attributes_data_of_1 x0).val :=
  produced (k:="attributes_data_of") (xs:=[x0.val])
    (y:=x0.val) r100 rfl (h0)

theorem make_decl_env_record_rem_2 (x0 : E .t_decl_env_record) (x1 : E .t_string) (h0 : Free x0.val) :
    Free (@F.decl_env_record_rem_2 x0 x1).val :=
  produced (k:="decl_env_record_rem") (xs:=[x0.val,x1.val])
    (y:=removeKey x0.val x1.val) r157 rfl (h0.remove x1.val)

theorem make_dret_2 (x0 : E .t_state) (x1 : E .t_full_descriptor) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.dret_2 x0 x1).val :=
  produced (k:="dret") (xs:=[x0.val,x1.val])
    (y:=.node "specret_val" [x0.val,x1.val]) r175 rfl (node ⟨h0,h1,trivial⟩)

theorem make_env_loc_global_env_record_0 :
    Free (@F.env_loc_global_env_record_0).val :=
  produced (k:="env_loc_global_env_record") (xs:=[])
    (y:=globalEnv) r178 rfl (trivial)

theorem make_env_record_write_3 (x0 : E .t_state) (x1 : E .t_env_loc) (x2 : E .t_env_record) (h0 : Free x0.val) (h1 : Free x1.val) (h2 : Free x2.val) :
    Free (@F.env_record_write_3 x0 x1 x2).val :=
  produced (k:="env_record_write") (xs:=[x0.val,x1.val,x2.val])
    (y:=envWrite x0.val x1.val x2.val) r182 rfl (h0.envWrite h1 h2)

theorem make_env_record_write_decl_env_5 (x0 : E .t_state) (x1 : E .t_env_loc) (x2 : E .t_string) (x3 : E .t_mutability) (x4 : E .t_value) (h0 : Free x0.val) (h1 : Free x1.val) (h2 : Free x2.val) (h3 : Free x3.val) (h4 : Free x4.val) :
    Free (@F.env_record_write_decl_env_5 x0 x1 x2 x3 x4).val :=
  produced (k:="env_record_write_decl_env") (xs:=[x0.val,x1.val,x2.val,x3.val,x4.val])
    (y:=let e := getKey (x0.val.atN 1) x1.val
        if e.tag == "env_record_decl" then envWrite x0.val x1.val
          (envDecl (putKey (e.atN 0) x2.val (pair x3.val x4.val))) else x0.val) r183 rfl (h0.writeDecl h1 h2 h3 h4)

theorem make_execution_ctx_initial_1 (x0 : E .t_bool) (h0 : Free x0.val) :
    Free (@F.execution_ctx_initial_1 x0).val :=
  produced (k:="execution_ctx_initial") (xs:=[x0.val])
    (y:=ctx rootLex rootLex (pre "prealloc_global") x0.val) r186 rfl (node ⟨(by trivial),(by trivial),(show Free (loc 21) from trivial),h0,trivial⟩)

theorem make_execution_ctx_intro_same_3 (x0 : E (.seq .t_env_loc)) (x1 : E .t_value) (x2 : E .t_bool) (h0 : Free x0.val) (h1 : Free x1.val) (h2 : Free x2.val) :
    Free (@F.execution_ctx_intro_same_3 x0 x1 x2).val :=
  produced (k:="execution_ctx_intro_same") (xs:=[x0.val,x1.val,x2.val])
    (y:=ctx x0.val x0.val x1.val x2.val) r187 rfl (node ⟨h0,h0,h1,h2,trivial⟩)

theorem make_execution_ctx_lexical_env_1 (x0 : E .t_execution_ctx) (h0 : Free x0.val) :
    Free (@F.execution_ctx_lexical_env_1 x0).val :=
  produced (k:="execution_ctx_lexical_env") (xs:=[x0.val])
    (y:=x0.val.atN 0) r188 rfl (h0.part 0)

theorem make_execution_ctx_this_binding_1 (x0 : E .t_execution_ctx) (h0 : Free x0.val) :
    Free (@F.execution_ctx_this_binding_1 x0).val :=
  produced (k:="execution_ctx_this_binding") (xs:=[x0.val])
    (y:=x0.val.atN 2) r190 rfl (h0.part 2)

theorem make_execution_ctx_variable_env_1 (x0 : E .t_execution_ctx) (h0 : Free x0.val) :
    Free (@F.execution_ctx_variable_env_1 x0).val :=
  produced (k:="execution_ctx_variable_env") (xs:=[x0.val])
    (y:=x0.val.atN 1) r191 rfl (h0.part 1)

theorem make_execution_ctx_with_lex_2 (x0 : E .t_execution_ctx) (x1 : E (.seq .t_env_loc)) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.execution_ctx_with_lex_2 x0 x1).val :=
  produced (k:="execution_ctx_with_lex") (xs:=[x0.val,x1.val])
    (y:=x0.val.replaceAt 0 x1.val) r192 rfl (h0.change 0 h1)

theorem make_execution_ctx_with_lex_same_2 (x0 : E .t_execution_ctx) (x1 : E (.seq .t_env_loc)) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.execution_ctx_with_lex_same_2 x0 x1).val :=
  produced (k:="execution_ctx_with_lex_same") (xs:=[x0.val,x1.val])
    (y:=(x0.val.replaceAt 0 x1.val).replaceAt 1 x1.val) r193 rfl ((h0.change 0 h1).change 1 h1)

theorem make_full_descriptor_some_1 (x0 : E .t_attributes) (h0 : Free x0.val) :
    Free (@F.full_descriptor_some_1 x0).val :=
  produced (k:="full_descriptor_some") (xs:=[x0.val])
    (y:=x0.val) r287 rfl (h0)

theorem make_funcbody_prog_1 (x0 : E .t_funcbody) (h0 : Free x0.val) :
    Free (@F.funcbody_prog_1 x0).val :=
  produced (k:="funcbody_prog") (xs:=[x0.val])
    (y:=x0.val.atN 0) r292 rfl (h0.part 0)

theorem make_funcdecl_body_1 (x0 : E .t_funcdecl) (h0 : Free x0.val) :
    Free (@F.funcdecl_body_1 x0).val :=
  produced (k:="funcdecl_body") (xs:=[x0.val])
    (y:=x0.val.atN 2) r293 rfl (h0.part 2)

theorem make_funcdecl_parameters_1 (x0 : E .t_funcdecl) (h0 : Free x0.val) :
    Free (@F.funcdecl_parameters_1 x0).val :=
  produced (k:="funcdecl_parameters") (xs:=[x0.val])
    (y:=x0.val.atN 1) r295 rfl (h0.part 1)

theorem make_lexical_env_alloc_decl_2 (x0 : E .t_state) (x1 : E (.seq .t_env_loc)) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.lexical_env_alloc_decl_2 x0 x1).val :=
  produced (k:="lexical_env_alloc_decl") (xs:=[x0.val,x1.val])
    (y:=allocEnv x0.val x1.val (envDecl nilV)) r306 rfl (h0.allocEnv h1 (by trivial))

theorem make_lexical_env_alloc_object_4 (x0 : E .t_state) (x1 : E (.seq .t_env_loc)) (x2 : E .t_object_loc) (x3 : E .t_bool) (h0 : Free x0.val) (h1 : Free x1.val) (h2 : Free x2.val) (h3 : Free x3.val) :
    Free (@F.lexical_env_alloc_object_4 x0 x1 x2 x3).val :=
  produced (k:="lexical_env_alloc_object") (xs:=[x0.val,x1.val,x2.val,x3.val])
    (y:=allocEnv x0.val x1.val (envObj x2.val x3.val)) r307 rfl (h0.allocEnv h1 (node ⟨h2,h3,trivial⟩))

theorem make_mutability_of_bool_1 (x0 : E .t_bool) :
    Free (@F.mutability_of_bool_1 x0).val :=
  produced (k:="mutability_of_bool") (xs:=[x0.val])
    (y:=atom (if x0.val == yes then "mutability_deletable" else "mutability_nondeletable")) r313 rfl (trivial)

theorem make_nil_0 {a : Ty} :
    Free (@F.nil_0 a).val :=
  produced (k:="nil") (xs:=[])
    (y:=nilV) r321 rfl (trivial)

theorem make_object_for_args_object_6 (x0 : E .t_object) (x1 : E .t_object_loc) (x2 : E .t_builtin_get) (x3 : E .t_builtin_get_own_prop) (x4 : E .t_builtin_define_own_prop) (x5 : E .t_builtin_delete) (h0 : Free x0.val) (h1 : Free x1.val) (h2 : Free x2.val) (h3 : Free x3.val) (h4 : Free x4.val) (h5 : Free x5.val) :
    Free (@F.object_for_args_object_6 x0 x1 x2 x3 x4 x5).val :=
  builtSlots (k:="object_for_args_object") (xs:=[x0.val,x1.val,x2.val,x3.val,x4.val,x5.val]) (o:=x0.val)
    (fields:=[
          ("object_parameter_map_",present x1.val),("object_get_",x2.val),
          ("object_get_own_prop_",x3.val),("object_define_own_prop_",x4.val),("object_delete_",x5.val)]) r339 rfl h0 ⟨h1.wrap,h2,h3,h4,h5,trivial⟩

theorem make_object_for_array_2 (x0 : E .t_object) (x1 : E .t_builtin_define_own_prop) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.object_for_array_2 x0 x1).val :=
  produced (k:="object_for_array") (xs:=[x0.val,x1.val])
    (y:=setSlot x0.val "object_define_own_prop_" x1.val) r340 rfl (h0.install _ h1)

theorem make_object_new_2 (x0 : E .t_value) (x1 : E .t_string) (h1 : Free x1.val) :
    Free (@F.object_new_2 x0 x1).val :=
  produced (k:="object_new") (xs:=[x0.val,x1.val])
    (y:=newObject x0.val x1.val) r350 rfl (h1.fresh x0.val)

theorem make_object_set_class_2 (x0 : E .t_object) (x1 : E .t_string) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.object_set_class_2 x0 x1).val :=
  produced (k:="object_set_class") (xs:=[x0.val,x1.val])
    (y:=x0.val.replaceAt 1 x1.val) r362 rfl (h0.change 1 h1)

theorem make_object_set_extensible_2 (x0 : E .t_object) (x1 : E .t_bool) (h0 : Free x0.val) :
    Free (@F.object_set_extensible_2 x0 x1).val :=
  produced (k:="object_set_extensible") (xs:=[x0.val,x1.val])
    (y:=modify x0.val fun a => {a with extensible:=x1.val == yes}) r363 rfl (h0.modify (fun _ a => a))

theorem make_object_set_proto_2 (x0 : E .t_object) (x1 : E .t_value) (h0 : Free x0.val) :
    Free (@F.object_set_proto_2 x0 x1).val :=
  produced (k:="object_set_proto") (xs:=[x0.val,x1.val])
    (y:=modify x0.val fun a => {a with prototype:=if x1.val == nullV then none else x1.val.acc?.join}) r365 rfl (h0.modify (fun _ a => a))

theorem make_object_with_details_8 (x0 : E .t_object) (x1 : E (.opt (.seq .t_env_loc))) (x2 : E (.opt (.seq .t_string))) (x3 : E (.opt .t_funcbody)) (x4 : E (.opt .t_object_loc)) (x5 : E (.opt .t_value)) (x6 : E (.opt (.seq .t_value))) (x7 : E (.opt .t_object_loc)) (h0 : Free x0.val) (h1 : Free x1.val) (h2 : Free x2.val) (h3 : Free x3.val) (h4 : Free x4.val) (h5 : Free x5.val) (h6 : Free x6.val) (h7 : Free x7.val) :
    Free (@F.object_with_details_8 x0 x1 x2 x3 x4 x5 x6 x7).val :=
  builtSlots (k:="object_with_details") (xs:=[x0.val,x1.val,x2.val,x3.val,x4.val,x5.val,x6.val,x7.val]) (o:=x0.val)
    (fields:=[
          ("object_scope_",x1.val),("object_formal_parameters_",x2.val),("object_code_",x3.val),
          ("object_target_function_",x4.val),("object_bound_this_",x5.val),
          ("object_bound_args_",x6.val),("object_parameter_map_",x7.val)]) r367 rfl h0 ⟨h1,h2,h3,h4,h5,h6,h7,trivial⟩

theorem make_object_with_extension_2 (x0 : E .t_object) (x1 : E .t_bool) (h0 : Free x0.val) :
    Free (@F.object_with_extension_2 x0 x1).val :=
  produced (k:="object_with_extension") (xs:=[x0.val,x1.val])
    (y:=modify x0.val fun a => {a with extensible:=x1.val == yes}) r368 rfl (h0.modify (fun _ a => a))

theorem make_object_with_get_2 (x0 : E .t_object) (x1 : E .t_builtin_get) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.object_with_get_2 x0 x1).val :=
  produced (k:="object_with_get") (xs:=[x0.val,x1.val])
    (y:=setSlot x0.val "object_get_" x1.val) r369 rfl (h0.install _ h1)

theorem make_object_with_get_own_property_2 (x0 : E .t_object) (x1 : E .t_builtin_get_own_prop) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.object_with_get_own_property_2 x0 x1).val :=
  produced (k:="object_with_get_own_property") (xs:=[x0.val,x1.val])
    (y:=setSlot x0.val "object_get_own_prop_" x1.val) r370 rfl (h0.install _ h1)

theorem make_object_with_invokation_4 (x0 : E .t_object) (x1 : E (.opt .t_construct)) (x2 : E (.opt .t_call)) (x3 : E (.opt .t_builtin_has_instance)) (h0 : Free x0.val) (h1 : Free x1.val) (h2 : Free x2.val) (h3 : Free x3.val) :
    Free (@F.object_with_invokation_4 x0 x1 x2 x3).val :=
  builtSlots (k:="object_with_invokation") (xs:=[x0.val,x1.val,x2.val,x3.val]) (o:=x0.val)
    (fields:=[
          ("object_construct_",x1.val),("object_call_",x2.val),("object_has_instance_",x3.val)]) r371 rfl h0 ⟨h1,h2,h3,trivial⟩

theorem make_object_with_primitive_value_2 (x0 : E .t_object) (x1 : E .t_value) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.object_with_primitive_value_2 x0 x1).val :=
  produced (k:="object_with_primitive_value") (xs:=[x0.val,x1.val])
    (y:=setSlot x0.val "object_prim_value_" (present x1.val)) r372 rfl (h0.install _ h1.wrap)

theorem make_object_write_3 (x0 : E .t_state) (x1 : E .t_object_loc) (x2 : E .t_object) (h0 : Free x0.val) (h1 : Free x1.val) (h2 : Free x2.val) :
    Free (@F.object_write_3 x0 x1 x2).val :=
  produced (k:="object_write") (xs:=[x0.val,x1.val,x2.val])
    (y:=store x0.val x1.val x2.val) r373 rfl (h0.store h1 h2)

theorem make_out_of_ext_expr_1 (x0 : E .t_ext_expr) (h0 : Free x0.val) :
    Free (@F.out_of_ext_expr_1 x0).val :=
  produced (k:="out_of_ext_expr") (xs:=[x0.val])
    (y:=outAt x0.val) r375 rfl (h0.outAt)

theorem make_out_of_ext_prog_1 (x0 : E .t_ext_prog) (h0 : Free x0.val) :
    Free (@F.out_of_ext_prog_1 x0).val :=
  produced (k:="out_of_ext_prog") (xs:=[x0.val])
    (y:=outAt x0.val) r376 rfl (h0.outAt)

theorem make_out_of_ext_spec_1 {a : Ty} (x0 : E (.request a)) (h0 : Free x0.val) :
    Free (@F.out_of_ext_spec_1 a x0).val :=
  produced (k:="out_of_ext_spec") (xs:=[x0.val])
    (y:=outAt x0.val) r377 rfl (h0.outAt)

theorem make_out_of_ext_stat_1 (x0 : E .t_ext_stat) (h0 : Free x0.val) :
    Free (@F.out_of_ext_stat_1 x0).val :=
  produced (k:="out_of_ext_stat") (xs:=[x0.val])
    (y:=outAt x0.val) r378 rfl (h0.outAt)

theorem make_out_ter_2 (x0 : E .t_state) (x1 : E .t_res) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.out_ter_2 x0 x1).val :=
  produced (k:="out_ter") (xs:=[x0.val,x1.val])
    (y:=.node "out_ter" [x0.val,Concrete.normal x1.val]) r379 rfl (h0.out (view h1))

theorem make_out_void_1 (x0 : E .t_state) (h0 : Free x0.val) :
    Free (@F.out_void_1 x0).val :=
  produced (k:="out_void") (xs:=[x0.val])
    (y:=.node "out_ter" [x0.val,result "normal"]) r380 rfl (h0.out (by trivial))

theorem make_ref_base_1 (x0 : E .t_ref) (h0 : Free x0.val) :
    Free (@F.ref_base_1 x0).val :=
  produced (k:="ref_base") (xs:=[x0.val])
    (y:=x0.val.atN 0) r453 rfl (h0.part 0)

theorem make_ref_create_env_loc_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_bool) (h0 : Free x0.val) (h1 : Free x1.val) (h2 : Free x2.val) :
    Free (@F.ref_create_env_loc_3 x0 x1 x2).val :=
  produced (k:="ref_create_env_loc") (xs:=[x0.val,x1.val,x2.val])
    (y:=.node "ref" [.node "ref_base_type_env_loc" [x0.val],x1.val,x2.val]) r456 rfl (node ⟨node ⟨h0,trivial⟩,h1,h2,trivial⟩)

theorem make_ref_create_value_3 (x0 : E .t_value) (x1 : E .t_string) (x2 : E .t_bool) (h0 : Free x0.val) (h1 : Free x1.val) (h2 : Free x2.val) :
    Free (@F.ref_create_value_3 x0 x1 x2).val :=
  produced (k:="ref_create_value") (xs:=[x0.val,x1.val,x2.val])
    (y:=.node "ref" [.node "ref_base_type_value" [x0.val],x1.val,x2.val]) r457 rfl (node ⟨node ⟨h0,trivial⟩,h1,h2,trivial⟩)

theorem make_res_break_1 (x0 : E .t_label) (h0 : Free x0.val) :
    Free (@F.res_break_1 x0).val :=
  produced (k:="res_break") (xs:=[x0.val])
    (y:=result "break" emptyRV x0.val) r467 rfl (Free.result (by trivial) h0)

theorem make_res_continue_1 (x0 : E .t_label) (h0 : Free x0.val) :
    Free (@F.res_continue_1 x0).val :=
  produced (k:="res_continue") (xs:=[x0.val])
    (y:=result "continue" emptyRV x0.val) r468 rfl (Free.result (by trivial) h0)

theorem make_res_empty_0 :
    Free (@F.res_empty_0).val :=
  produced (k:="res_empty") (xs:=[])
    (y:=result "normal") r469 rfl (Free.result (by trivial) (by trivial))

theorem make_res_normal_1 (x0 : E .t_resvalue) (h0 : Free x0.val) :
    Free (@F.res_normal_1 x0).val :=
  produced (k:="res_normal") (xs:=[x0.val])
    (y:=result "normal" x0.val) r472 rfl (h0.result (by trivial))

theorem make_res_overwrite_value_if_empty_2 (x0 : E .t_resvalue) (x1 : E .t_res) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.res_overwrite_value_if_empty_2 x0 x1).val :=
  produced (k:="res_overwrite_value_if_empty") (xs:=[x0.val,x1.val])
    (y:=if x1.val.atN 1 == emptyRV then x1.val.replaceAt 1 x0.val else x1.val) r473 rfl (h0.overwrite h1)

theorem make_res_return_1 (x0 : E .t_resvalue) (h0 : Free x0.val) :
    Free (@F.res_return_1 x0).val :=
  produced (k:="res_return") (xs:=[x0.val])
    (y:=result "return" x0.val) r474 rfl (h0.result (by trivial))

theorem make_res_throw_1 (x0 : E .t_resvalue) (h0 : Free x0.val) :
    Free (@F.res_throw_1 x0).val :=
  produced (k:="res_throw") (xs:=[x0.val])
    (y:=result "throw" x0.val) r475 rfl (h0.result (by trivial))

theorem make_res_value_1 (x0 : E .t_res) (h0 : Free x0.val) :
    Free (@F.res_value_1 x0).val :=
  produced (k:="res_value") (xs:=[x0.val])
    (y:=x0.val.atN 1) r477 rfl (h0.part 1)

theorem make_resvalue_ref_1 (x0 : E .t_ref) (h0 : Free x0.val) :
    Free (@F.resvalue_ref_1 x0).val :=
  produced (k:="resvalue_ref") (xs:=[x0.val])
    (y:=asVal x0.val) r484 rfl (h0.asValue)

theorem make_resvalue_value_1 (x0 : E .t_value) (h0 : Free x0.val) :
    Free (@F.resvalue_value_1 x0).val :=
  produced (k:="resvalue_value") (xs:=[x0.val])
    (y:=asVal x0.val) r485 rfl (h0.asValue)

theorem make_ret_2 {a : Ty} (x0 : E .t_state) (x1 : E a) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.ret_2 a x0 x1).val :=
  produced (k:="ret") (xs:=[x0.val,x1.val])
    (y:=.node "specret_val" [x0.val,x1.val]) r486 rfl (node ⟨h0,h1,trivial⟩)

theorem make_spec_identifier_resolution_2 (x0 : E .t_execution_ctx) (x1 : E .t_string) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.spec_identifier_resolution_2 x0 x1).val :=
  produced (k:="spec_identifier_resolution") (xs:=[x0.val,x1.val])
    (y:=.node "spec_lexical_env_get_identifier_ref" [x0.val.atN 0,x1.val,x0.val.atN 3]) r765 rfl (node ⟨h0.part 0,h1,h0.part 3,trivial⟩)

theorem make_spec_to_primitive_auto_1 (x0 : E .t_value) (h0 : Free x0.val) :
    Free (@F.spec_to_primitive_auto_1 x0).val :=
  produced (k:="spec_to_primitive_auto") (xs:=[x0.val])
    (y:=.node "spec_to_primitive" [x0.val,absent]) r897 rfl (node ⟨h0,trivial,trivial⟩)

theorem make_state_initial_0 :
    Free (@F.state_initial_0).val :=
  produced (k:="state_initial") (xs:=[])
    (y:=initial) r983 rfl (initial_free)

theorem make_sym38 {a : Ty} (x0 : E (.seq a)) (x1 : E a) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.sym38 a x0 x1).val :=
  produced (k:="&") (xs:=[x0.val,x1.val])
    (y:=ls (x0.val.args ++ [x1.val])) r38 rfl (node (h0.parts.join ⟨h1,trivial⟩))

theorem make_sym47 {a : Ty} (x0 : E a) (x1 : E (.seq a)) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.sym47 a x0 x1).val :=
  produced (k:="::") (xs:=[x0.val,x1.val])
    (y:=ls (x0.val :: x1.val.args)) r47 rfl (node ⟨h0,h1.parts⟩)

theorem make_type_of_1 (x0 : E .t_value) :
    Free (@F.type_of_1 x0).val :=
  produced (k:="type_of") (xs:=[x0.val])
    (y:=atom ("type_" ++ x0.val.ty)) r1001 rfl (trivial)

theorem make_unsome_default_2 {a : Ty} (x0 : E a) (x1 : E (.opt a)) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.unsome_default_2 a x0 x1).val :=
  produced (k:="unsome_default") (xs:=[x0.val,x1.val])
    (y:=x1.val.orElseV x0.val) r1013 rfl (h1.orElseV h0)

theorem make_value_object_1 (x0 : E .t_object_loc) (h0 : Free x0.val) :
    Free (@F.value_object_1 x0).val :=
  produced (k:="value_object") (xs:=[x0.val])
    (y:=asVal x0.val) r1015 rfl (h0.asValue)

theorem make_value_prim_1 (x0 : E .t_prim) (h0 : Free x0.val) :
    Free (@F.value_prim_1 x0).val :=
  produced (k:="value_prim") (xs:=[x0.val])
    (y:=asVal x0.val) r1016 rfl (h0.asValue)

theorem make_vret_2 (x0 : E .t_state) (x1 : E .t_value) (h0 : Free x0.val) (h1 : Free x1.val) :
    Free (@F.vret_2 x0 x1).val :=
  produced (k:="vret") (xs:=[x0.val,x1.val])
    (y:=.node "specret_val" [x0.val,asVal x1.val]) r1018 rfl (node ⟨h0,h1.asValue,trivial⟩)

theorem expose_attributes_data_of_1 (x0 : E .t_attributes_data)
    (ok : (@F.attributes_data_of_1 x0).val.ok = true) (p : Free (@F.attributes_data_of_1 x0).val) : FreeList [x0.val] :=
  field (x:=x0.val) (k:="attributes_data_of") r100 rfl ok p

theorem expose_dret_2 (x0 : E .t_state) (x1 : E .t_full_descriptor)
    (ok : (@F.dret_2 x0 x1).val.ok = true) (p : Free (@F.dret_2 x0 x1).val) : FreeList [x0.val,x1.val] :=
  saved (x:=x0.val) (y:=x1.val) (k:="dret") r175 rfl ok p

theorem expose_full_descriptor_some_1 (x0 : E .t_attributes)
    (ok : (@F.full_descriptor_some_1 x0).val.ok = true) (p : Free (@F.full_descriptor_some_1 x0).val) : FreeList [x0.val] :=
  field (x:=x0.val) (k:="full_descriptor_some") r287 rfl ok p

theorem expose_out_ter_2 (x0 : E .t_state) (x1 : E .t_res)
    (ok : (@F.out_ter_2 x0 x1).val.ok = true) (p : Free (@F.out_ter_2 x0 x1).val) : FreeList [x0.val,x1.val] :=
  uncaught (x:=x0.val) (y:=x1.val) ok p

theorem expose_out_void_1 (x0 : E .t_state)
    (ok : (@F.out_void_1 x0).val.ok = true) (p : Free (@F.out_void_1 x0).val) : FreeList [x0.val] :=
  unitResult (x:=x0.val) ok p

theorem expose_prim_string_1 (x0 : E .t_string)
    (ok : (@F.prim_string_1 x0).val.ok = true) (p : Free (@F.prim_string_1 x0).val) : FreeList [x0.val] :=
  captured (x:=x0.val) (k:="prim_string") r440 rfl ok p

theorem expose_res_normal_1 (x0 : E .t_resvalue)
    (ok : (@F.res_normal_1 x0).val.ok = true) (p : Free (@F.res_normal_1 x0).val) : FreeList [x0.val] :=
  resultField (x:=x0.val) (k:="res_normal") r472 "normal" rfl ok p

theorem expose_res_return_1 (x0 : E .t_resvalue)
    (ok : (@F.res_return_1 x0).val.ok = true) (p : Free (@F.res_return_1 x0).val) : FreeList [x0.val] :=
  resultField (x:=x0.val) (k:="res_return") r474 "return" rfl ok p

theorem expose_resvalue_ref_1 (x0 : E .t_ref)
    (ok : (@F.resvalue_ref_1 x0).val.ok = true) (p : Free (@F.resvalue_ref_1 x0).val) : FreeList [x0.val] :=
  captured (x:=x0.val) (k:="resvalue_ref") r484 rfl ok p

theorem expose_resvalue_value_1 (x0 : E .t_value)
    (ok : (@F.resvalue_value_1 x0).val.ok = true) (p : Free (@F.resvalue_value_1 x0).val) : FreeList [x0.val] :=
  captured (x:=x0.val) (k:="resvalue_value") r485 rfl ok p

theorem expose_ret_2 {a : Ty} (x0 : E .t_state) (x1 : E a)
    (ok : (@F.ret_2 a x0 x1).val.ok = true) (p : Free (@F.ret_2 a x0 x1).val) : FreeList [x0.val,x1.val] :=
  saved (x:=x0.val) (y:=x1.val) (k:="ret") r486 rfl ok p

theorem expose_specret_val_2 {a : Ty} (x0 : E .t_state) (x1 : E a)
    (ok : (@F.specret_val_2 a x0 x1).val.ok = true) (p : Free (@F.specret_val_2 a x0 x1).val) : FreeList [x0.val,x1.val] :=
  saved (x:=x0.val) (y:=x1.val) (k:="specret_val") r903 rfl ok p

theorem expose_value_prim_1 (x0 : E .t_prim)
    (ok : (@F.value_prim_1 x0).val.ok = true) (p : Free (@F.value_prim_1 x0).val) : FreeList [x0.val] :=
  captured (x:=x0.val) (k:="value_prim") r1016 rfl ok p

theorem expose_vret_2 (x0 : E .t_state) (x1 : E .t_value)
    (ok : (@F.vret_2 x0 x1).val.ok = true) (p : Free (@F.vret_2 x0 x1).val) : FreeList [x0.val,x1.val] :=
  savedValue (x:=x0.val) (y:=x1.val) ok p

end JsProof.JSCert.Typed.NoSymbols
