import JSiteReachTransfer
import JSiteReachSlots0
import JSiteReachSlots1
import JSiteReachSlots2
import JSiteReachSlots3
import JSiteReachSlots4
import JSiteReachSlots5

namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily20 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family20 cfg g xs) : Transfer base g xs :=
  Execution.Family20.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 _v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_arg_obj_1_3 v0 (@F.false_0) (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))))).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outState v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_binding_inst_arg_obj_1" [v0.val,(@F.false_0).val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3))))).mp (availableSlot ((readNode (k:="spec_binding_inst_arg_obj_1") (xs:=[v0.val,(@F.false_0).val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val]) r522 marker522 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_binding_inst_arg_obj_1" [v0.val,(@F.false_0).val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3)))))
    have p1 : Post base (.expr v2 v3 (F.spec_env_record_create_set_mutable_binding_5 v0 (F.lit19) (F.None_0) v4 (F.false_0)) v5) := firstChild prior
    have h1 : Entry base (.expr v2 v3 (F.spec_env_record_create_set_mutable_binding_5 v0 (F.lit19) (F.None_0) v4 (F.false_0)) v5) := ⟨z3, (.inl (neutral (k:="spec_env_record_create_set_mutable_binding") (xs:=[v0.val,(@F.lit19).val,(@F.None_0 .t_bool).val,(@F.value_object_1 v4).val,(@F.false_0).val]) r699 marker699))⟩
    have d1 : Return base (.expr v2 v3 (F.spec_env_record_create_set_mutable_binding_5 v0 (F.lit19) (F.None_0) v4 (F.false_0)) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 _v2 _v3 _v4 _entry result origin _prior => by
    exact ⟨((Reach.outVoid v1 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.expr v2 v3 (F.spec_env_record_has_binding_2 v1 v4) v0) := firstChild prior
    have h1 : Entry base (.expr v2 v3 (F.spec_env_record_has_binding_2 v1 v4) v0) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_has_binding") (xs:=[v1.val,v4.val]) r706 marker706))⟩
    have d1 : Return base (.expr v2 v3 (F.spec_env_record_has_binding_2 v1 v4) v0) := p1.2.2 h1
    have p2 : Post base (.expr v2 v3 (F.spec_binding_inst_var_decls_1_6 v1 v4 v5 v6 v7 v0) v8) := later prior
    have h2 : Entry base (.expr v2 v3 (F.spec_binding_inst_var_decls_1_6 v1 v4 v5 v6 v7 v0) v8) := ⟨origin.1, (.inl ((node (k:="spec_binding_inst_var_decls_1") (xs:=[v1.val,v4.val,v5.val,v6.val,v7.val,v0.val]) r538 marker538 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v2 v3 (F.spec_binding_inst_var_decls_1_6 v1 v4 v5 v6 v7 v0) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_var_decls_1_6 v0 v4 v5 v6 v7 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outState v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_var_decls_1" [v0.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_var_decls_1") (xs:=[v0.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r538 marker538 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_var_decls_1" [v0.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))
    have p1 : Post base (.expr v2 v3 (F.spec_binding_inst_var_decls_4 v0 v5 v6 v7) v8) := firstChild prior
    have h1 : Entry base (.expr v2 v3 (F.spec_binding_inst_var_decls_4 v0 v5 v6 v7) v8) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_var_decls") (xs:=[v0.val,v5.val,v6.val,v7.val]) r537 marker537))⟩
    have d1 : Return base (.expr v2 v3 (F.spec_binding_inst_var_decls_4 v0 v5 v6 v7) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_var_decls_1_6 v1 v5 v6 v7 v8 (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v3.val := (Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_var_decls_1" [v1.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_var_decls_1") (xs:=[v1.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r538 marker538 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_var_decls_1" [v1.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))
    have p1 : Post base (.expr v3 v4 (F.spec_env_record_create_set_mutable_binding_5 v1 v5 (F.Some_1 v7) (F.undef_0) v8) v0) := firstChild prior
    have h1 : Entry base (.expr v3 v4 (F.spec_env_record_create_set_mutable_binding_5 v1 v5 (F.Some_1 v7) (F.undef_0) v8) v0) := ⟨z3, (.inl (neutral (k:="spec_env_record_create_set_mutable_binding") (xs:=[v1.val,v5.val,(@F.Some_1 .t_bool v7).val,(@F.value_prim_1 (@F.undef_0)).val,v8.val]) r699 marker699))⟩
    have d1 : Return base (.expr v3 v4 (F.spec_env_record_create_set_mutable_binding_5 v1 v5 (F.Some_1 v7) (F.undef_0) v8) v0) := p1.2.2 h1
    have p2 : Post base (.expr v3 v4 (F.spec_binding_inst_var_decls_2_5 v1 v6 v7 v8 v0) v9) := later prior
    have h2 : Entry base (.expr v3 v4 (F.spec_binding_inst_var_decls_2_5 v1 v6 v7 v8 v0) v9) := ⟨z3, (.inl ((node (k:="spec_binding_inst_var_decls_2") (xs:=[v1.val,v6.val,v7.val,v8.val,v0.val]) r539 marker539 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v3 v4 (F.spec_binding_inst_var_decls_2_5 v1 v6 v7 v8 v0) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_var_decls_2_5 v0 v4 v5 v6 (@F.out_void_1 v2)).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outVoid v2 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_var_decls_2" [v0.val,v4.val,v5.val,v6.val,(@F.out_void_1 v2).val] i3))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_var_decls_2") (xs:=[v0.val,v4.val,v5.val,v6.val,(@F.out_void_1 v2).val]) r539 marker539 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_var_decls_2" [v0.val,v4.val,v5.val,v6.val,(@F.out_void_1 v2).val] i3)))))))
    have p1 : Post base (.expr v2 v3 (F.spec_binding_inst_var_decls_4 v0 v4 v5 v6) v7) := firstChild prior
    have h1 : Entry base (.expr v2 v3 (F.spec_binding_inst_var_decls_4 v0 v4 v5 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_var_decls") (xs:=[v0.val,v4.val,v5.val,v6.val]) r537 marker537))⟩
    have d1 : Return base (.expr v2 v3 (F.spec_binding_inst_var_decls_4 v0 v4 v5 v6) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v2 v3 (F.spec_binding_inst_1_5 v4 v5 v6 v7 v0) v8) := firstChild prior
    have h2 : Entry base (.expr v2 v3 (F.spec_binding_inst_1_5 v4 v5 v6 v7 v0) v8) := ⟨origin.1, (.inl (neutral (k:="spec_binding_inst_1") (xs:=[v4.val,v5.val,v6.val,v7.val,v0.val]) r513 marker513))⟩
    have d2 : Return base (.expr v2 v3 (F.spec_binding_inst_1_5 v4 v5 v6 v7 v0) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v2 v3 (F.spec_binding_inst_formal_params_4 v6 v7 v1 (F.prog_intro_strictness_1 v5)) v0) := firstChild prior
    have h2 : Entry base (.expr v2 v3 (F.spec_binding_inst_formal_params_4 v6 v7 v1 (F.prog_intro_strictness_1 v5)) v0) := ⟨origin.1, (.inl (neutral (k:="spec_binding_inst_formal_params") (xs:=[v6.val,v7.val,v1.val,(@F.prog_intro_strictness_1 v5).val]) r524 marker524))⟩
    have d2 : Return base (.expr v2 v3 (F.spec_binding_inst_formal_params_4 v6 v7 v1 (F.prog_intro_strictness_1 v5)) v0) := p2.2.2 h2
    have p3 : Post base (.expr v2 v3 (F.spec_binding_inst_2_7 (F.codetype_func_0) v4 v5 v1 v6 v7 v0) v8) := later prior
    have h3 : Entry base (.expr v2 v3 (F.spec_binding_inst_2_7 (F.codetype_func_0) v4 v5 v1 v6 v7 v0) v8) := ⟨origin.1, (.inl ((node (k:="spec_binding_inst_2") (xs:=[(@F.codetype_func_0).val,v4.val,v5.val,v1.val,v6.val,v7.val,v0.val]) r514 marker514 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v2 v3 (F.spec_binding_inst_2_7 (F.codetype_func_0) v4 v5 v1 v6 v7 v0) v8) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_2_7 (@F.codetype_func_0) v4 v5 v1 v6 v7 (@F.out_void_1 v2)).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outVoid v2 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_2" [(@F.codetype_func_0).val,v4.val,v5.val,v1.val,v6.val,v7.val,(@F.out_void_1 v2).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_2") (xs:=[(@F.codetype_func_0).val,v4.val,v5.val,v1.val,v6.val,v7.val,(@F.out_void_1 v2).val]) r514 marker514 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_2" [(@F.codetype_func_0).val,v4.val,v5.val,v1.val,v6.val,v7.val,(@F.out_void_1 v2).val] i3)))))))))
    have p1 : Post base (.expr v2 v3 (F.spec_binding_inst_3_6 (F.codetype_func_0) (F.Some_1 v4) v5 v1 v6 v7) v8) := firstChild prior
    have h1 : Entry base (.expr v2 v3 (F.spec_binding_inst_3_6 (F.codetype_func_0) (F.Some_1 v4) v5 v1 v6 v7) v8) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_3") (xs:=[(@F.codetype_func_0).val,(@F.Some_1 .t_object_loc v4).val,v5.val,v1.val,v6.val,v7.val]) r515 marker515))⟩
    have d1 : Return base (.expr v2 v3 (F.spec_binding_inst_3_6 (F.codetype_func_0) (F.Some_1 v4) v5 v1 v6 v7) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v1 v2 (F.spec_binding_inst_3_6 v3 (F.None_0) v4 (F.nil_0) v5 v0) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_binding_inst_3_6 v3 (F.None_0) v4 (F.nil_0) v5 v0) v6) := ⟨origin.1, (.inl (neutral (k:="spec_binding_inst_3") (xs:=[v3.val,(@F.None_0 .t_object_loc).val,v4.val,(@F.nil_0 .t_string).val,v5.val,v0.val]) r515 marker515))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_binding_inst_3_6 v3 (F.None_0) v4 (F.nil_0) v5 v0) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v2 v3 (F.spec_binding_inst_function_decls_4 v1 v7 (F.prog_intro_strictness_1 v6) v0) v10) := firstChild prior
    have h3 : Entry base (.expr v2 v3 (F.spec_binding_inst_function_decls_4 v1 v7 (F.prog_intro_strictness_1 v6) v0) v10) := ⟨origin.1, (.inl (neutral (k:="spec_binding_inst_function_decls") (xs:=[v1.val,v7.val,(@F.prog_intro_strictness_1 v6).val,v0.val]) r529 marker529))⟩
    have d3 : Return base (.expr v2 v3 (F.spec_binding_inst_function_decls_4 v1 v7 (F.prog_intro_strictness_1 v6) v0) v10) := p3.2.2 h3
    have p4 : Post base (.expr v2 v3 (F.spec_binding_inst_4_8 v4 v5 v6 v8 v9 v0 v1 v10) v11) := later prior
    have h4 : Entry base (.expr v2 v3 (F.spec_binding_inst_4_8 v4 v5 v6 v8 v9 v0 v1 v10) v11) := ⟨origin.1, (.inl ((node (k:="spec_binding_inst_4") (xs:=[v4.val,v5.val,v6.val,v8.val,v9.val,v0.val,v1.val,v10.val]) r516 marker516 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v2 v3 (F.spec_binding_inst_4_8 v4 v5 v6 v8 v9 v0 v1 v10) v11) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 v10 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_4_8 v5 v6 v7 v8 v9 v0 v1 (@F.out_void_1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v3.val := (Reach.outVoid v3 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_4" [v5.val,v6.val,v7.val,v8.val,v9.val,v0.val,v1.val,(@F.out_void_1 v3).val] i3)))))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_4") (xs:=[v5.val,v6.val,v7.val,v8.val,v9.val,v0.val,v1.val,(@F.out_void_1 v3).val]) r516 marker516 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_4" [v5.val,v6.val,v7.val,v8.val,v9.val,v0.val,v1.val,(@F.out_void_1 v3).val] i3))))))))))
    have p1 : Post base (.expr v3 v4 (F.spec_binding_inst_5_7 v5 v6 v7 v8 v9 v0 v1) v10) := firstChild prior
    have h1 : Entry base (.expr v3 v4 (F.spec_binding_inst_5_7 v5 v6 v7 v8 v9 v0 v1) v10) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_5") (xs:=[v5.val,v6.val,v7.val,v8.val,v9.val,v0.val,v1.val]) r517 marker517))⟩
    have d1 : Return base (.expr v3 v4 (F.spec_binding_inst_5_7 v5 v6 v7 v8 v9 v0 v1) v10) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _entry _result origin prior => by
    have p1 : Post base (.expr v2 v3 (F.spec_env_record_has_binding_2 v1 (F.lit19)) v0) := firstChild prior
    have h1 : Entry base (.expr v2 v3 (F.spec_env_record_has_binding_2 v1 (F.lit19)) v0) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_has_binding") (xs:=[v1.val,(@F.lit19).val]) r706 marker706))⟩
    have d1 : Return base (.expr v2 v3 (F.spec_env_record_has_binding_2 v1 (F.lit19)) v0) := p1.2.2 h1
    have p2 : Post base (.expr v2 v3 (F.spec_binding_inst_6_8 v4 v5 v6 v7 v8 v9 v1 v0) v10) := later prior
    have h2 : Entry base (.expr v2 v3 (F.spec_binding_inst_6_8 v4 v5 v6 v7 v8 v9 v1 v0) v10) := ⟨origin.1, (.inl ((node (k:="spec_binding_inst_6") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v1.val,v0.val]) r518 marker518 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v2 v3 (F.spec_binding_inst_6_8 v4 v5 v6 v7 v8 v9 v1 v0) v10) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 v10 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_6_8 (@F.codetype_func_0) (@F.Some_1 .t_object_loc v5) v6 v7 v8 v9 v1 (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v3.val := (Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_6" [(@F.codetype_func_0).val,(@F.Some_1 .t_object_loc v5).val,v6.val,v7.val,v8.val,v9.val,v1.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_6") (xs:=[(@F.codetype_func_0).val,(@F.Some_1 .t_object_loc v5).val,v6.val,v7.val,v8.val,v9.val,v1.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r518 marker518 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_6" [(@F.codetype_func_0).val,(@F.Some_1 .t_object_loc v5).val,v6.val,v7.val,v8.val,v9.val,v1.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))))
    have p1 : Post base (.expr v3 v4 (F.spec_binding_inst_arg_obj_5 v5 v7 v8 v1 (F.prog_intro_strictness_1 v6)) v0) := firstChild prior
    have h1 : Entry base (.expr v3 v4 (F.spec_binding_inst_arg_obj_5 v5 v7 v8 v1 (F.prog_intro_strictness_1 v6)) v0) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_arg_obj") (xs:=[v5.val,v7.val,v8.val,v1.val,(@F.prog_intro_strictness_1 v6).val]) r521 marker521))⟩
    have d1 : Return base (.expr v3 v4 (F.spec_binding_inst_arg_obj_5 v5 v7 v8 v1 (F.prog_intro_strictness_1 v6)) v0) := p1.2.2 h1
    have p2 : Post base (.expr v3 v4 (F.spec_binding_inst_7_4 v6 v9 v1 v0) v10) := later prior
    have h2 : Entry base (.expr v3 v4 (F.spec_binding_inst_7_4 v6 v9 v1 v0) v10) := ⟨z3, (.inl ((node (k:="spec_binding_inst_7") (xs:=[v6.val,v9.val,v1.val,v0.val]) r519 marker519 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v3 v4 (F.spec_binding_inst_7_4 v6 v9 v1 v0) v10) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_7_4 v3 v4 v5 (@F.out_void_1 v1)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outVoid v1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_7" [v3.val,v4.val,v5.val,(@F.out_void_1 v1).val] i3)))))).mp (availableSlot ((readNode (k:="spec_binding_inst_7") (xs:=[v3.val,v4.val,v5.val,(@F.out_void_1 v1).val]) r519 marker519 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_7" [v3.val,v4.val,v5.val,(@F.out_void_1 v1).val] i3))))))
    have p1 : Post base (.expr v1 v2 (F.spec_binding_inst_8_3 v3 v4 v5) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_binding_inst_8_3 v3 v4 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_8") (xs:=[v3.val,v4.val,v5.val]) r520 marker520))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_binding_inst_8_3 v3 v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_6_8 v4 v5 v6 v7 v8 v9 v0 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v10)))))).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outState v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v10)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_6" [v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v0.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v10))))).val] i3)))))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_6") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v0.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v10))))).val]) r518 marker518 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_6" [v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v0.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v10))))).val] i3))))))))))
    have p2 : Post base (.expr v2 v3 (F.spec_binding_inst_8_3 v6 v9 v0) v11) := firstChild prior
    have h2 : Entry base (.expr v2 v3 (F.spec_binding_inst_8_3 v6 v9 v0) v11) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_8") (xs:=[v6.val,v9.val,v0.val]) r520 marker520))⟩
    have d2 : Return base (.expr v2 v3 (F.spec_binding_inst_8_3 v6 v9 v0) v11) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v3 (F.spec_binding_inst_var_decls_4 v1 (F.prog_vardecl_1 v4) v5 (F.prog_intro_strictness_1 v4)) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v3 (F.spec_binding_inst_var_decls_4 v1 (F.prog_vardecl_1 v4) v5 (F.prog_intro_strictness_1 v4)) v6) := ⟨origin.1, (.inl (neutral (k:="spec_binding_inst_var_decls") (xs:=[v1.val,(@F.prog_vardecl_1 v4).val,v5.val,(@F.prog_intro_strictness_1 v4).val]) r537 marker537))⟩
    have d1 : Return base (.expr v0 v3 (F.spec_binding_inst_var_decls_4 v1 (F.prog_vardecl_1 v4) v5 (F.prog_intro_strictness_1 v4)) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 _v4 v5 v6 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v2 v3 (F.spec_creating_function_object_4 (F.nil_0) v1 v5 (F.true_0)) v6) := firstChild prior
    have h3 : Entry base (.expr v2 v3 (F.spec_creating_function_object_4 (F.nil_0) v1 v5 (F.true_0)) v6) := ⟨origin.1, (.inl (neutral (k:="spec_creating_function_object") (xs:=[(@F.nil_0 .t_string).val,v1.val,v5.val,(@F.true_0).val]) r678 marker678))⟩
    have d3 : Return base (.expr v2 v3 (F.spec_creating_function_object_4 (F.nil_0) v1 v5 (F.true_0)) v6) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 _v1 v2 v3 v4 _v5 v6 v7 _g1 _g2 _g3 _entry _result origin prior => by
    have p4 : Post base (.expr v3 v4 (F.spec_creating_function_object_4 (F.sym47 v0 (F.nil_0)) v2 v6 (F.true_0)) v7) := firstChild prior
    have h4 : Entry base (.expr v3 v4 (F.spec_creating_function_object_4 (F.sym47 v0 (F.nil_0)) v2 v6 (F.true_0)) v7) := ⟨origin.1, (.inl (neutral (k:="spec_creating_function_object") (xs:=[(@F.sym47 .t_string v0 (@F.nil_0 .t_string)).val,v2.val,v6.val,(@F.true_0).val]) r678 marker678))⟩
    have d4 : Return base (.expr v3 v4 (F.spec_creating_function_object_4 (F.sym47 v0 (F.nil_0)) v2 v6 (F.true_0)) v7) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v5) v7) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v5) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v0.val,v5.val]) r832 marker832))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v5) v7) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_args_obj_get_1_5 v3 v4 v5 v0 v7) v6) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_args_obj_get_1_5 v3 v4 v5 v0 v7) v6) := ⟨origin.1, (.inl ((node (k:="spec_args_obj_get_1") (xs:=[v3.val,v4.val,v5.val,v0.val,v7.val]) r498 marker498 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_args_obj_get_1_5 v3 v4 v5 v0 v7) v6) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_get_1_5 v3 v4 v5 v6 (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 (@F.full_descriptor_undef_0) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_1" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] i3))))))).mp (availableSlot ((readNode (k:="spec_args_obj_get_1") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val]) r498 marker498 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_1" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] i3)))))))
    have p1 : Post base (.expr v0 v2 (F.spec_object_get_1_4 (F.builtin_get_function_0) v3 v4 v5) v7) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.spec_object_get_1_4 (F.builtin_get_function_0) v3 v4 v5) v7) := ⟨z3, (.inl (neutral (k:="spec_object_get_1") (xs:=[(@F.builtin_get_function_0).val,v3.val,v4.val,v5.val]) r829 marker829))⟩
    have d1 : Return base (.expr v0 v2 (F.spec_object_get_1_4 (F.builtin_get_function_0) v3 v4 v5) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_get_1_5 v3 v4 v5 v6 (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v7))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 (@F.full_descriptor_some_1 v7) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_1" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v7)).val] i3))))))).mp (availableSlot ((readNode (k:="spec_args_obj_get_1") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v7)).val]) r498 marker498 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_1" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v7)).val] i3)))))))
    have p1 : Post base (.expr v0 v2 (F.spec_object_get_2 v6 v5) v8) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.spec_object_get_2 v6 v5) v8) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v6.val,v5.val]) r828 marker828))⟩
    have d1 : Return base (.expr v0 v2 (F.spec_object_get_2 v6 v5) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v4) v8) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v4) v8) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v0.val,v4.val]) r832 marker832))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v4) v8) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_args_obj_define_own_prop_1_6 v3 v4 v5 v6 v0 v8) v7) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_args_obj_define_own_prop_1_6 v3 v4 v5 v6 v0 v8) v7) := ⟨origin.1, (.inl ((node (k:="spec_args_obj_define_own_prop_1") (xs:=[v3.val,v4.val,v5.val,v6.val,v0.val,v8.val]) r488 marker488 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_args_obj_define_own_prop_1_6 v3 v4 v5 v6 v0 v8) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 v10 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_define_own_prop_1_6 v4 v5 v6 v7 v8 (@F.ret_2 .t_full_descriptor v1 v9)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v9 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.ret_2 .t_full_descriptor v1 v9).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_args_obj_define_own_prop_1") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,(@F.ret_2 .t_full_descriptor v1 v9).val]) r488 marker488 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.ret_2 .t_full_descriptor v1 v9).val] i3))))))))
    have p1 : Post base (.expr v1 v3 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v4 v5 v6 (F.false_0)) v0) := firstChild prior
    have h1 : Entry base (.expr v1 v3 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v4 v5 v6 (F.false_0)) v0) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v4.val,v5.val,v6.val,(@F.false_0).val]) r789 marker789))⟩
    have d1 : Return base (.expr v1 v3 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v4 v5 v6 (F.false_0)) v0) := p1.2.2 h1
    have p2 : Post base (.expr v1 v3 (F.spec_args_obj_define_own_prop_2_7 v4 v5 v6 v7 v8 v9 v0) v10) := later prior
    have h2 : Entry base (.expr v1 v3 (F.spec_args_obj_define_own_prop_2_7 v4 v5 v6 v7 v8 v9 v0) v10) := ⟨z3, (.inl ((node (k:="spec_args_obj_define_own_prop_2") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v0.val]) r489 marker489 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v3 (F.spec_args_obj_define_own_prop_2_7 v4 v5 v6 v7 v8 v9 v0) v10) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

theorem transferFamily21 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family21 cfg g xs) : Transfer base g xs :=
  Execution.Family21.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_define_own_prop_2_7 v2 v3 v4 v5 v6 v7 (@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v8.val := (Reach.outState v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_2" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_args_obj_define_own_prop_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r489 marker489 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_2" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))
    have p1 : Post base (.expr v8 v1 (F.spec_object_define_own_prop_reject_1 v5) v9) := firstChild prior
    have h1 : Entry base (.expr v8 v1 (F.spec_object_define_own_prop_reject_1 v5) v9) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_reject") (xs:=[v5.val]) r823 marker823))⟩
    have d1 : Return base (.expr v8 v1 (F.spec_object_define_own_prop_reject_1 v5) v9) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _g1 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_define_own_prop_2_7 v3 v4 v5 v6 v7 (@F.full_descriptor_some_1 v8) (@F.out_ter_2 v9 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v9.val := (Reach.outState v9 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.full_descriptor_some_1 v8).val,(@F.out_ter_2 v9 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_args_obj_define_own_prop_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.full_descriptor_some_1 v8).val,(@F.out_ter_2 v9 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r489 marker489 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.full_descriptor_some_1 v8).val,(@F.out_ter_2 v9 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))
    have p2 : Post base (.expr v9 v2 (F.spec_object_delete_3 v7 v4 (F.false_0)) v0) := firstChild prior
    have h2 : Entry base (.expr v9 v2 (F.spec_object_delete_3 v7 v4 (F.false_0)) v0) := ⟨z3, (.inl (neutral (k:="spec_object_delete") (xs:=[v7.val,v4.val,(@F.false_0).val]) r825 marker825))⟩
    have d2 : Return base (.expr v9 v2 (F.spec_object_delete_3 v7 v4 (F.false_0)) v0) := p2.2.2 h2
    have p3 : Post base (.expr v9 v2 (F.spec_args_obj_define_own_prop_5_1 v0) v10) := later prior
    have h3 : Entry base (.expr v9 v2 (F.spec_args_obj_define_own_prop_5_1 v0) v10) := ⟨z3, (.inl ((node (k:="spec_args_obj_define_own_prop_5") (xs:=[v0.val]) r492 marker492 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v9 v2 (F.spec_args_obj_define_own_prop_5_1 v0) v10) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_define_own_prop_2_7 v4 v5 v6 v7 v8 (@F.full_descriptor_some_1 v9) (@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v10.val := (Reach.outState v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_2" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.full_descriptor_some_1 v9).val,(@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_args_obj_define_own_prop_2") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,(@F.full_descriptor_some_1 v9).val,(@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r489 marker489 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_2" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.full_descriptor_some_1 v9).val,(@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))
    have p3 : Post base (.expr v10 v3 (F.spec_object_put_4 v8 v5 v0 v7) v1) := firstChild prior
    have h3 : Entry base (.expr v10 v3 (F.spec_object_put_4 v8 v5 v0 v7) v1) := ⟨z3, (.inl (neutral (k:="spec_object_put") (xs:=[v8.val,v5.val,v0.val,v7.val]) r844 marker844))⟩
    have d3 : Return base (.expr v10 v3 (F.spec_object_put_4 v8 v5 v0 v7) v1) := p3.2.2 h3
    have p4 : Post base (.expr v10 v3 (F.spec_args_obj_define_own_prop_3_6 v4 v5 v6 v7 v8 v1) v11) := later prior
    have h4 : Entry base (.expr v10 v3 (F.spec_args_obj_define_own_prop_3_6 v4 v5 v6 v7 v8 v1) v11) := ⟨z3, (.inl ((node (k:="spec_args_obj_define_own_prop_3") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,v1.val]) r490 marker490 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v10 v3 (F.spec_args_obj_define_own_prop_3_6 v4 v5 v6 v7 v8 v1) v11) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_define_own_prop_3_6 v2 v3 v4 v5 v6 (@F.out_void_1 v7)).val.ok = true := entry.2.2
    have z3 : Retains base v7.val := (Reach.outVoid v7 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_3" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.out_void_1 v7).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_args_obj_define_own_prop_3") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.out_void_1 v7).val]) r490 marker490 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_3" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.out_void_1 v7).val] i3))))))))
    have p1 : Post base (.expr v7 v1 (F.spec_args_obj_define_own_prop_4_5 v2 v3 v4 v5 v6) v8) := firstChild prior
    have h1 : Entry base (.expr v7 v1 (F.spec_args_obj_define_own_prop_4_5 v2 v3 v4 v5 v6) v8) := ⟨z3, (.inl (neutral (k:="spec_args_obj_define_own_prop_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r491 marker491))⟩
    have d1 : Return base (.expr v7 v1 (F.spec_args_obj_define_own_prop_4_5 v2 v3 v4 v5 v6) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_define_own_prop_2_7 v2 v3 v4 v5 v6 (@F.full_descriptor_some_1 v7) (@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v8.val := (Reach.outState v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_2" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_args_obj_define_own_prop_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r489 marker489 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_2" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))
    have p3 : Post base (.expr v8 v1 (F.spec_args_obj_define_own_prop_4_5 v2 v3 v4 v5 v6) v9) := firstChild prior
    have h3 : Entry base (.expr v8 v1 (F.spec_args_obj_define_own_prop_4_5 v2 v3 v4 v5 v6) v9) := ⟨z3, (.inl (neutral (k:="spec_args_obj_define_own_prop_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r491 marker491))⟩
    have d3 : Return base (.expr v8 v1 (F.spec_args_obj_define_own_prop_4_5 v2 v3 v4 v5 v6) v9) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 _v3 v4 _v5 _v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v1 v2 (F.spec_object_delete_3 v7 v4 (F.false_0)) v0) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_delete_3 v7 v4 (F.false_0)) v0) := ⟨origin.1, (.inl (neutral (k:="spec_object_delete") (xs:=[v7.val,v4.val,(@F.false_0).val]) r825 marker825))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_delete_3 v7 v4 (F.false_0)) v0) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_args_obj_define_own_prop_5_1 v0) v8) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_args_obj_define_own_prop_5_1 v0) v8) := ⟨origin.1, (.inl ((node (k:="spec_args_obj_define_own_prop_5") (xs:=[v0.val]) r492 marker492 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_args_obj_define_own_prop_5_1 v0) v8) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_define_own_prop_5_1 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))))).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outState v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) (Site.first (Site.inputs "spec_args_obj_define_own_prop_5" [(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3))).mp (availableSlot ((readNode (k:="spec_args_obj_define_own_prop_5") (xs:=[(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val]) r492 marker492 i3) origin.2).1 (Site.first (Site.inputs "spec_args_obj_define_own_prop_5" [(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)))
    have p1 : Post base (.expr v2 v1 (F.spec_args_obj_define_own_prop_6_0) v4) := firstChild prior
    have h1 : Entry base (.expr v2 v1 (F.spec_args_obj_define_own_prop_6_0) v4) := ⟨z3, (.inl (neutral (k:="spec_args_obj_define_own_prop_6") (xs:=[]) r493 marker493))⟩
    have d1 : Return base (.expr v2 v1 (F.spec_args_obj_define_own_prop_6_0) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 _v3 _v4 _v5 _v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_args_obj_define_own_prop_6_0) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_args_obj_define_own_prop_6_0) v7) := ⟨origin.1, (.inl (neutral (k:="spec_args_obj_define_own_prop_6") (xs:=[]) r493 marker493))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_args_obj_define_own_prop_6_0) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_define_own_prop_2_7 v2 v3 v4 v5 v6 (@F.full_descriptor_undef_0) (@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v7.val := (Reach.outState v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_2" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.full_descriptor_undef_0).val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_args_obj_define_own_prop_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.full_descriptor_undef_0).val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r489 marker489 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_define_own_prop_2" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.full_descriptor_undef_0).val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))
    have p1 : Post base (.expr v7 v1 (F.spec_args_obj_define_own_prop_6_0) v8) := firstChild prior
    have h1 : Entry base (.expr v7 v1 (F.spec_args_obj_define_own_prop_6_0) v8) := ⟨z3, (.inl (neutral (k:="spec_args_obj_define_own_prop_6") (xs:=[]) r493 marker493))⟩
    have d1 : Return base (.expr v7 v1 (F.spec_args_obj_define_own_prop_6_0) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v4) v7) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v4) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v0.val,v4.val]) r832 marker832))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_object_get_own_prop_2 v0 v4) v7) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_args_obj_delete_1_5 v3 v4 v5 v0 v7) v6) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_args_obj_delete_1_5 v3 v4 v5 v0 v7) v6) := ⟨origin.1, (.inl ((node (k:="spec_args_obj_delete_1") (xs:=[v3.val,v4.val,v5.val,v0.val,v7.val]) r494 marker494 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_args_obj_delete_1_5 v3 v4 v5 v0 v7) v6) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_delete_1_5 v4 v5 v6 v7 (@F.ret_2 .t_full_descriptor v1 v8)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v8 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_delete_1" [v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v8).val] i3))))))).mp (availableSlot ((readNode (k:="spec_args_obj_delete_1") (xs:=[v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v8).val]) r494 marker494 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_delete_1" [v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v8).val] i3)))))))
    have p1 : Post base (.expr v1 v3 (F.spec_object_delete_1_4 (F.builtin_delete_default_0) v4 v5 v6) v0) := firstChild prior
    have h1 : Entry base (.expr v1 v3 (F.spec_object_delete_1_4 (F.builtin_delete_default_0) v4 v5 v6) v0) := ⟨z3, (.inl (neutral (k:="spec_object_delete_1") (xs:=[(@F.builtin_delete_default_0).val,v4.val,v5.val,v6.val]) r826 marker826))⟩
    have d1 : Return base (.expr v1 v3 (F.spec_object_delete_1_4 (F.builtin_delete_default_0) v4 v5 v6) v0) := p1.2.2 h1
    have p2 : Post base (.expr v1 v3 (F.spec_args_obj_delete_2_6 v4 v5 v6 v7 v8 v0) v9) := later prior
    have h2 : Entry base (.expr v1 v3 (F.spec_args_obj_delete_2_6 v4 v5 v6 v7 v8 v0) v9) := ⟨z3, (.inl ((node (k:="spec_args_obj_delete_2") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,v0.val]) r495 marker495 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v3 (F.spec_args_obj_delete_2_6 v4 v5 v6 v7 v8 v0) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_delete_2_6 v3 v4 v5 v6 (@F.full_descriptor_some_1 v7) (@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v8.val := (Reach.outState v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_delete_2" [v3.val,v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_args_obj_delete_2") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r495 marker495 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_delete_2" [v3.val,v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.out_ter_2 v8 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))
    have p1 : Post base (.expr v8 v2 (F.spec_object_delete_3 v6 v4 (F.false_0)) v0) := firstChild prior
    have h1 : Entry base (.expr v8 v2 (F.spec_object_delete_3 v6 v4 (F.false_0)) v0) := ⟨z3, (.inl (neutral (k:="spec_object_delete") (xs:=[v6.val,v4.val,(@F.false_0).val]) r825 marker825))⟩
    have d1 : Return base (.expr v8 v2 (F.spec_object_delete_3 v6 v4 (F.false_0)) v0) := p1.2.2 h1
    have p2 : Post base (.expr v8 v2 (F.spec_args_obj_delete_3_1 v0) v9) := later prior
    have h2 : Entry base (.expr v8 v2 (F.spec_args_obj_delete_3_1 v0) v9) := ⟨z3, (.inl ((node (k:="spec_args_obj_delete_3") (xs:=[v0.val]) r496 marker496 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v8 v2 (F.spec_args_obj_delete_3_1 v0) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_delete_3_1 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))))).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outState v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) (Site.first (Site.inputs "spec_args_obj_delete_3" [(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3))).mp (availableSlot ((readNode (k:="spec_args_obj_delete_3") (xs:=[(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val]) r496 marker496 i3) origin.2).1 (Site.first (Site.inputs "spec_args_obj_delete_3" [(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)))
    have p1 : Post base (.expr v2 v1 (F.spec_args_obj_delete_4_1 (F.true_0)) v4) := firstChild prior
    have h1 : Entry base (.expr v2 v1 (F.spec_args_obj_delete_4_1 (F.true_0)) v4) := ⟨z3, (.inl (neutral (k:="spec_args_obj_delete_4") (xs:=[(@F.true_0).val]) r497 marker497))⟩
    have d1 : Return base (.expr v2 v1 (F.spec_args_obj_delete_4_1 (F.true_0)) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_delete_2_6 v2 v3 v4 v5 v6 (@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))))).val.ok = true := entry.2.2
    have z3 : Retains base v7.val := (Reach.outState v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_delete_2" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_args_obj_delete_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val]) r495 marker495 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_delete_2" [v2.val,v3.val,v4.val,v5.val,v6.val,(@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] i3))))))))
    have p2 : Post base (.expr v7 v1 (F.spec_args_obj_delete_4_1 v8) v9) := firstChild prior
    have h2 : Entry base (.expr v7 v1 (F.spec_args_obj_delete_4_1 v8) v9) := ⟨z3, (.inl (neutral (k:="spec_args_obj_delete_4") (xs:=[v8.val]) r497 marker497))⟩
    have d2 : Return base (.expr v7 v1 (F.spec_args_obj_delete_4_1 v8) v9) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.expr v1 v2 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v0) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v0) := ⟨origin.1, (.inl (neutral (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_object_0).val,(@F.nil_0 .t_value).val]) r666 marker666))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v0) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_arguments_object_map_1_6 v3 v4 v5 v6 v7 v0) v8) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_arguments_object_map_1_6 v3 v4 v5 v6 v7 v0) v8) := ⟨origin.1, (.inl ((node (k:="spec_arguments_object_map_1") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v0.val]) r504 marker504 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_arguments_object_map_1_6 v3 v4 v5 v6 v7 v0) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_arguments_object_map_1_6 v3 v4 v5 v6 v7 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8))))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_1" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_arguments_object_map_1") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val]) r504 marker504 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_1" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val] i3))))))))
    have p1 : Post base (.expr v0 v2 (F.spec_arguments_object_map_2_8 v3 v4 v5 v6 v7 v8 (F.nil_0) (F.sym43 (F.length_1 v5) (F.sym45))) v9) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.spec_arguments_object_map_2_8 v3 v4 v5 v6 v7 v8 (F.nil_0) (F.sym43 (F.length_1 v5) (F.sym45))) v9) := ⟨z3, (.inl (neutral (k:="spec_arguments_object_map_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.nil_0 .t_string).val,(@F.sym43 (@F.length_1 .t_value v5) (@F.sym45)).val]) r505 marker505))⟩
    have d1 : Return base (.expr v0 v2 (F.spec_arguments_object_map_2_8 v3 v4 v5 v6 v7 v8 (F.nil_0) (F.sym43 (F.length_1 v5) (F.sym45))) v9) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 _v3 _v4 _v5 _v6 v7 v8 _v9 v10 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_arguments_object_map_8_3 v2 v7 v8) v10) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_arguments_object_map_8_3 v2 v7 v8) v10) := ⟨origin.1, (.inl (neutral (k:="spec_arguments_object_map_8") (xs:=[v2.val,v7.val,v8.val]) r511 marker511))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_arguments_object_map_8_3 v2 v7 v8) v10) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _v12 v13 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v2 v3 (F.spec_object_define_own_prop_4 v4 (F.convert_prim_to_string_1 v11) v0 (F.false_0)) v1) := firstChild prior
    have h3 : Entry base (.expr v2 v3 (F.spec_object_define_own_prop_4 v4 (F.convert_prim_to_string_1 v11) v0 (F.false_0)) v1) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v4.val,(@F.convert_prim_to_string_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v11))).val,(@F.descriptor_of_attributes_1 v0).val,(@F.false_0).val]) r788 marker788))⟩
    have d3 : Return base (.expr v2 v3 (F.spec_object_define_own_prop_4 v4 (F.convert_prim_to_string_1 v11) v0 (F.false_0)) v1) := p3.2.2 h3
    have p4 : Post base (.expr v2 v3 (F.spec_arguments_object_map_3_9 v4 v5 v6 v7 v8 v9 v10 v11 v1) v13) := later prior
    have h4 : Entry base (.expr v2 v3 (F.spec_arguments_object_map_3_9 v4 v5 v6 v7 v8 v9 v10 v11 v1) v13) := ⟨origin.1, (.inl ((node (k:="spec_arguments_object_map_3") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,v11.val,v1.val]) r506 marker506 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v2 v3 (F.spec_arguments_object_map_3_9 v4 v5 v6 v7 v8 v9 v10 v11 v1) v13) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _g1 entry _result origin prior => by
    have i3 : (@F.spec_arguments_object_map_3_9 v2 v3 v4 v5 v6 v7 v8 v9 (@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v11)))))).val.ok = true := entry.2.2
    have z3 : Retains base v10.val := (Reach.outState v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v11)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_3" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v11))))).val] i3))))))))))).mp (availableSlot ((readNode (k:="spec_arguments_object_map_3") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v11))))).val]) r506 marker506 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_3" [v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v10 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v11))))).val] i3)))))))))))
    have p2 : Post base (.expr v10 v1 (F.spec_arguments_object_map_2_8 v2 v3 v4 v5 v6 v7 v8 (F.sym43 v9 (F.sym45))) v12) := firstChild prior
    have h2 : Entry base (.expr v10 v1 (F.spec_arguments_object_map_2_8 v2 v3 v4 v5 v6 v7 v8 (F.sym43 v9 (F.sym45))) v12) := ⟨z3, (.inl (neutral (k:="spec_arguments_object_map_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.sym43 v9 (@F.sym45)).val]) r505 marker505))⟩
    have d2 : Return base (.expr v10 v1 (F.spec_arguments_object_map_2_8 v2 v3 v4 v5 v6 v7 v8 (F.sym43 v9 (F.sym45))) v12) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_arguments_object_map_3_9 v3 v4 v5 v6 v7 v8 v9 v10 (@F.out_ter_2 v11 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v12)))))).val.ok = true := entry.2.2
    have z3 : Retains base v11.val := (Reach.outState v11 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v12)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_3" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,(@F.out_ter_2 v11 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v12))))).val] i3))))))))))).mp (availableSlot ((readNode (k:="spec_arguments_object_map_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,(@F.out_ter_2 v11 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v12))))).val]) r506 marker506 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_3" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,(@F.out_ter_2 v11 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v12))))).val] i3)))))))))))
    have p3 : Post base (.expr v11 v2 (F.spec_arguments_object_map_2_8 v3 v4 v5 v6 v7 v8 v9 (F.sym43 v10 (F.sym45))) v13) := firstChild prior
    have h3 : Entry base (.expr v11 v2 (F.spec_arguments_object_map_2_8 v3 v4 v5 v6 v7 v8 v9 (F.sym43 v10 (F.sym45))) v13) := ⟨z3, (.inl (neutral (k:="spec_arguments_object_map_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.sym43 v10 (@F.sym45)).val]) r505 marker505))⟩
    have d3 : Return base (.expr v11 v2 (F.spec_arguments_object_map_2_8 v3 v4 v5 v6 v7 v8 v9 (F.sym43 v10 (F.sym45))) v13) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_arguments_object_map_3_9 v3 v4 v5 v6 v7 v8 v9 v10 (@F.out_ter_2 v11 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v12)))))).val.ok = true := entry.2.2
    have z3 : Retains base v11.val := (Reach.outState v11 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v12)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_3" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,(@F.out_ter_2 v11 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v12))))).val] i3))))))))))).mp (availableSlot ((readNode (k:="spec_arguments_object_map_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,(@F.out_ter_2 v11 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v12))))).val]) r506 marker506 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_arguments_object_map_3" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,(@F.out_ter_2 v11 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v12))))).val] i3)))))))))))
    have p3 : Post base (.expr v11 v2 (F.spec_arguments_object_map_4_9 v3 v4 v5 v6 v7 v8 v9 v10 v0) v13) := firstChild prior
    have h3 : Entry base (.expr v11 v2 (F.spec_arguments_object_map_4_9 v3 v4 v5 v6 v7 v8 v9 v10 v0) v13) := ⟨z3, (.inl (neutral (k:="spec_arguments_object_map_4") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v9.val,v10.val,v0.val]) r507 marker507))⟩
    have d3 : Return base (.expr v11 v2 (F.spec_arguments_object_map_4_9 v3 v4 v5 v6 v7 v8 v9 v10 v0) v13) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _entry _result origin prior => by
    have p1 : Post base (.expr v1 v2 (F.spec_make_arg_getter_2 v11 v6) v0) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_make_arg_getter_2 v11 v6) v0) := ⟨origin.1, (.inl (neutral (k:="spec_make_arg_getter") (xs:=[v11.val,v6.val]) r772 marker772))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_make_arg_getter_2 v11 v6) v0) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_arguments_object_map_5_10 v3 v4 v5 v6 v7 v8 (F.sym47 v11 v9) v10 v11 v0) v12) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_arguments_object_map_5_10 v3 v4 v5 v6 v7 v8 (F.sym47 v11 v9) v10 v11 v0) v12) := ⟨origin.1, (.inl ((node (k:="spec_arguments_object_map_5") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.sym47 .t_string v11 v9).val,v10.val,v11.val,v0.val]) r508 marker508 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_arguments_object_map_5_10 v3 v4 v5 v6 v7 v8 (F.sym47 v11 v9) v10 v11 v0) v12) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

end JsProof.JSCert.Typed.Reach
