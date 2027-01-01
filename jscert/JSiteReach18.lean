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

theorem transferFamily18 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : T) (step : Execution.Family18 cfg g xs) : Transfer base g xs :=
  Execution.Family18.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 _v3 v4 v5 v6 _v7 v8 _entry _result origin prior => by
    have p1 : Post base (.expr v1 v2 (F.spec_object_has_prop_2 v6 v4) v0) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_has_prop_2 v6 v4) v0) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_prop") (xs:=[v6.val,v4.val]) r841 marker841))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_has_prop_2 v6 v4) v0) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_env_record_get_binding_value_2_4 v4 v5 v6 v0) v8) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_env_record_get_binding_value_2_4 v4 v5 v6 v0) v8) := ⟨origin.1, (.inl ((node (k:="spec_env_record_get_binding_value_2") (xs:=[v4.val,v5.val,v6.val,v0.val]) r705 marker705 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_env_record_get_binding_value_2_4 v4 v5 v6 v0) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_env_record_get_binding_value_2_4 v2 v3 v4 (@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v5.val := (Reach.outState v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_env_record_get_binding_value_2" [v2.val,v3.val,v4.val,(@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))).mp (availableSlot ((readNode (k:="spec_env_record_get_binding_value_2") (xs:=[v2.val,v3.val,v4.val,(@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r705 marker705 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_env_record_get_binding_value_2" [v2.val,v3.val,v4.val,(@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))
    have p1 : Post base (.expr v5 v1 (F.spec_error_or_cst_3 v3 (F.native_error_ref_0) (F.undef_0)) v6) := firstChild prior
    have h1 : Entry base (.expr v5 v1 (F.spec_error_or_cst_3 v3 (F.native_error_ref_0) (F.undef_0)) v6) := ⟨z3, (.inl (neutral (k:="spec_error_or_cst") (xs:=[v3.val,(@F.native_error_ref_0).val,(@F.value_prim_1 (@F.undef_0)).val]) r720 marker720))⟩
    have d1 : Return base (.expr v5 v1 (F.spec_error_or_cst_3 v3 (F.native_error_ref_0) (F.undef_0)) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_env_record_get_binding_value_2_4 v2 v3 v4 (@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v5.val := (Reach.outState v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_env_record_get_binding_value_2" [v2.val,v3.val,v4.val,(@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))).mp (availableSlot ((readNode (k:="spec_env_record_get_binding_value_2") (xs:=[v2.val,v3.val,v4.val,(@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r705 marker705 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_env_record_get_binding_value_2" [v2.val,v3.val,v4.val,(@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))
    have p1 : Post base (.expr v5 v1 (F.spec_object_get_2 v4 v2) v6) := firstChild prior
    have h1 : Entry base (.expr v5 v1 (F.spec_object_get_2 v4 v2) v6) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v4.val,v2.val]) r828 marker828))⟩
    have d1 : Return base (.expr v5 v1 (F.spec_object_get_2 v4 v2) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_env_record_delete_binding_1_3 v2 v3 v5) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_env_record_delete_binding_1_3 v2 v3 v5) v4) := ⟨origin.1, (admittedDelete v3 g1 p2.1.2.2)⟩
    have d2 : Return base (.expr v0 v1 (F.spec_env_record_delete_binding_1_3 v2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 _v3 v4 v5 v6 v7 v8 g1 g2 entry result origin _prior => by
    have i1 : v2.val.ok = true := entry.1
    have i3 : (@F.spec_env_record_delete_binding_1_3 v4 v5 (@F.env_record_decl_1 v6)).val.ok = true := entry.2.2
    have z3 : Retains base v7.val := branch v7 v2 v4 v6 v5 v0 v8 (deleteBound v2 v4 v5 (F.env_record_decl_1 v6) i3 origin.1 origin.2) (transfer (branchValue (branchAnd g2).1) (alternatives (v0 = (F.mutability_deletable_0)) (@F.env_record_write_3 v2 v4 (@F.env_record_decl_1 (@F.decl_env_record_rem_2 v6 v5))) v2 (by exact (@total_env_record_write_3 v2 v4 (@F.env_record_decl_1 (@F.decl_env_record_rem_2 v6 v5)) i1 (Witness.total v4 rfl) (@total_env_record_decl_1 (@F.decl_env_record_rem_2 v6 v5) (@total_decl_env_record_rem_2 v6 v5 (first (inputs "decl_env_record_binds" [v6.val,v5.val,v0.val,v1.val] (positive g1))) (first (rest (inputs "decl_env_record_binds" [v6.val,v5.val,v0.val,v1.val] (positive g1))))).2).2 (by rw [widthState v2 (Stored.stateFits v2 i1)]; decide)).2) i1)) g2 origin.1
    exact ⟨((Reach.outState v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))) result).mpr z3), noMore⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 v3 v4 _v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_delete_3 v4 v3 (F.throw_false_0)) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_delete_3 v4 v3 (F.throw_false_0)) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_delete") (xs:=[v4.val,v3.val,(@F.throw_false_0).val]) r825 marker825))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_delete_3 v4 v3 (F.throw_false_0)) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_env_record_implicit_this_value_1_2 v2 v4) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_env_record_implicit_this_value_1_2 v2 v4) v3) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_implicit_this_value_1") (xs:=[v2.val,v4.val]) r709 marker709))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_env_record_implicit_this_value_1_2 v2 v4) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 _v2 _v3 _v4 v5 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v5)) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 v3 v4 v5 g1 _g2 g3 entry result origin _prior => by
    have i3 : (@F.spec_env_record_create_immutable_binding_2 v3 v4).val.ok = true := entry.2.2
    have z3 : Retains base v5.val := move g3 (declarationWrite v1 v3 v4 (@F.mutability_uninitialized_immutable_0) (@F.value_prim_1 (@F.undef_0)) (Stored.safeDeclare v1 v3 v4 (@F.mutability_uninitialized_immutable_0) (@F.value_prim_1 (@F.undef_0)) (first (inputs "env_record_binds" [v1.val,v3.val,(@F.env_record_decl_1 v0).val] (positive g1))) (Witness.total v3 rfl) (first (rest (inputs "spec_env_record_create_immutable_binding" [v3.val,v4.val] i3))) (@total_mutability_uninitialized_immutable_0).2 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2 origin.1)
    exact ⟨((Reach.outVoid v5 result).mpr z3), noMore⟩)
  (fun v0 v1 v2 _v3 v4 v5 v6 v7 g1 g2 g3 entry result origin _prior => by
    have i3 : (@F.spec_env_record_initialize_immutable_binding_3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : Retains base v7.val := move g3 (declarationWrite v2 v4 v5 (@F.mutability_immutable_0) v6 (Stored.safeDeclare v2 v4 v5 (@F.mutability_immutable_0) v6 (first (inputs "env_record_binds" [v2.val,v4.val,(@F.env_record_decl_1 v0).val] (positive g1))) (Witness.total v4 rfl) (first (rest (inputs "decl_env_record_binds" [v0.val,v5.val,(@F.mutability_uninitialized_immutable_0).val,v1.val] (positive g2)))) (@total_mutability_immutable_0).2 (first (rest (rest (inputs "spec_env_record_initialize_immutable_binding" [v4.val,v5.val,v6.val] i3))))).2 origin.1)
    exact ⟨((Reach.outVoid v7 result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_env_record_create_mutable_binding_3 v2 v3 v4) v8) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_env_record_create_mutable_binding_3 v2 v3 v4) v8) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_create_mutable_binding") (xs:=[v2.val,v3.val,v4.val]) r695 marker695))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_env_record_create_mutable_binding_3 v2 v3 v4) v8) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_env_record_create_set_mutable_binding_1_5 v8 v2 v3 v5 v6) v7) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_env_record_create_set_mutable_binding_1_5 v8 v2 v3 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="spec_env_record_create_set_mutable_binding_1") (xs:=[v8.val,v2.val,v3.val,v5.val,v6.val]) r700 marker700 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_env_record_create_set_mutable_binding_1_5 v8 v2 v3 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_env_record_create_set_mutable_binding_1_5 (@F.out_void_1 v0) v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outVoid v0 (Site.first (Site.inputs "spec_env_record_create_set_mutable_binding_1" [(@F.out_void_1 v0).val,v3.val,v4.val,v5.val,v6.val] i3))).mp (availableSlot ((readNode (k:="spec_env_record_create_set_mutable_binding_1") (xs:=[(@F.out_void_1 v0).val,v3.val,v4.val,v5.val,v6.val]) r700 marker700 i3) origin.2).1 (Site.first (Site.inputs "spec_env_record_create_set_mutable_binding_1" [(@F.out_void_1 v0).val,v3.val,v4.val,v5.val,v6.val] i3)))
    have p1 : Post base (.expr v0 v2 (F.spec_env_record_set_mutable_binding_4 v3 v4 v5 v6) v7) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.spec_env_record_set_mutable_binding_4 v3 v4 v5 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_env_record_set_mutable_binding") (xs:=[v3.val,v4.val,v5.val,v6.val]) r711 marker711))⟩
    have d1 : Return base (.expr v0 v2 (F.spec_env_record_set_mutable_binding_4 v3 v4 v5 v6) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 _v3 v4 v5 v6 v7 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_entering_eval_code_3 v4 v5 v6).val.ok = true := entry.2.2
    have p3 : Post base (.expr v2 v1 (F.spec_entering_eval_code_1_3 v5 v6 v0) v7) := firstChild prior
    have h3 : Entry base (.expr v2 v1 (F.spec_entering_eval_code_1_3 v5 v6 v0) v7) := ⟨origin.1, (.inl ((node (k:="spec_entering_eval_code_1") (xs:=[v5.val,v6.val,v0.val]) r687 marker687 p3.1.2.2).mpr ⟨trivial, ((readNode (k:="spec_entering_eval_code") (xs:=[v4.val,v5.val,v6.val]) r686 marker686 i3) origin.2).2.1, trivial⟩))⟩
    have d3 : Return base (.expr v2 v1 (F.spec_entering_eval_code_1_3 v5 v6 v0) v7) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 _g2 entry _result origin prior => by
    have i1 : v5.val.ok = true := entry.1
    have i2 : v6.val.ok = true := entry.2.1
    have i3 : (@F.spec_entering_eval_code_1_3 v7 v8 v0).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := unpack v1 v2 (choose (holds v0) (F.lexical_env_alloc_decl_2 v5 (F.execution_ctx_lexical_env_1 v6)) (F.sym42 (F.execution_ctx_lexical_env_1 v6) v5)) g1 (transfer g1 (alternatives (holds v0) (@F.lexical_env_alloc_decl_2 v5 (@F.execution_ctx_lexical_env_1 v6)) (@F.sym42 (.seq .t_env_loc) .t_state (@F.execution_ctx_lexical_env_1 v6) v5) (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v5 (Stored.stateFits v5 i1); exact (@total_lexical_env_alloc_decl_2 v5 (@F.execution_ctx_lexical_env_1 v6) i1 (by exact (@total_execution_ctx_lexical_env_1 v6 i2 (by rw [widthContext v6 (Stored.contextFits v6 i2)]; decide)).2) (by rw [widthState v5 (Stored.stateFits v5 i1)]; decide) w_0_0 w_0_1).2) (@total_sym42 (.seq .t_env_loc) .t_state (@F.execution_ctx_lexical_env_1 v6) v5 (by exact (@total_execution_ctx_lexical_env_1 v6 i2 (by rw [widthContext v6 (Stored.contextFits v6 i2)]; decide)).2) i1).2)) (Reach.optional (holds v0) (@F.lexical_env_alloc_decl_2 v5 (@F.execution_ctx_lexical_env_1 v6)) (@F.sym42 (.seq .t_env_loc) .t_state (@F.execution_ctx_lexical_env_1 v6) v5) (Reach.declarative v5 (@F.execution_ctx_lexical_env_1 v6) origin.1) (Reach.paired (@F.execution_ctx_lexical_env_1 v6) v5 origin.1))
    have p3 : Post base (.expr v2 v3 (F.spec_binding_inst_4 (F.codetype_eval_0) (F.None_0) (F.funcbody_prog_1 v7) (F.nil_0)) v4) := firstChild prior
    have h3 : Entry base (.expr v2 v3 (F.spec_binding_inst_4 (F.codetype_eval_0) (F.None_0) (F.funcbody_prog_1 v7) (F.nil_0)) v4) := ⟨z3, (.inl (neutral (k:="spec_binding_inst") (xs:=[(@F.codetype_eval_0).val,(@F.None_0 .t_object_loc).val,(@F.funcbody_prog_1 v7).val,(@F.nil_0 .t_value).val]) r512 marker512))⟩
    have d3 : Return base (.expr v2 v3 (F.spec_binding_inst_4 (F.codetype_eval_0) (F.None_0) (F.funcbody_prog_1 v7) (F.nil_0)) v4) := p3.2.2 h3
    have p4 : Post base (.expr v2 v3 (F.spec_entering_eval_code_2_2 v4 v8) v9) := later prior
    have h4 : Entry base (.expr v2 v3 (F.spec_entering_eval_code_2_2 v4 v8) v9) := ⟨z3, (.inl ((node (k:="spec_entering_eval_code_2") (xs:=[v4.val,v8.val]) r688 marker688 p4.1.2.2).mpr ⟨fun _ => d3, ((readNode (k:="spec_entering_eval_code_1") (xs:=[v7.val,v8.val,v0.val]) r687 marker687 i3) origin.2).2.1, trivial⟩))⟩
    have d4 : Return base (.expr v2 v3 (F.spec_entering_eval_code_2_2 v4 v8) v9) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 entry _result origin prior => by
    have i3 : (@F.spec_entering_eval_code_2_2 (@F.out_void_1 v2) v3).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outVoid v2 (Site.first (Site.inputs "spec_entering_eval_code_2" [(@F.out_void_1 v2).val,v3.val] i3))).mp (availableSlot ((readNode (k:="spec_entering_eval_code_2") (xs:=[(@F.out_void_1 v2).val,v3.val]) r688 marker688 i3) origin.2).1 (Site.first (Site.inputs "spec_entering_eval_code_2" [(@F.out_void_1 v2).val,v3.val] i3)))
    have p1 : Post base (.expr v2 v1 v3 v4) := firstChild prior
    have h1 : Entry base (.expr v2 v1 v3 v4) := ⟨z3, (.inl ((readNode (k:="spec_entering_eval_code_2") (xs:=[(@F.out_void_1 v2).val,v3.val]) r688 marker688 i3) origin.2).2.1)⟩
    have d1 : Return base (.expr v2 v1 v3 v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_entering_func_code_4 v2 v3 v4 v7).val.ok = true := entry.2.2
    have p3 : Post base (.expr v0 v1 (F.spec_entering_func_code_1_6 v2 v4 v5 v3 v6 v7) v8) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_entering_func_code_1_6 v2 v4 v5 v3 v6 v7) v8) := ⟨origin.1, (.inl ((node (k:="spec_entering_func_code_1") (xs:=[v2.val,v4.val,v5.val,v3.val,v6.val,v7.val]) r690 marker690 p3.1.2.2).mpr ⟨trivial, ((readNode (k:="spec_entering_func_code") (xs:=[v2.val,v3.val,v4.val,v7.val]) r689 marker689 i3) origin.2).2.1, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_entering_func_code_1_6 v2 v4 v5 v3 v6 v7) v8) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_entering_func_code_1_6 v2 v3 v4 v5 (@F.strictness_true_0) v6).val.ok = true := entry.2.2
    have p1 : Post base (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.true_0) v4 v5 v6) v7) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.true_0) v4 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="spec_entering_func_code_3") (xs:=[v2.val,v3.val,(@F.true_0).val,v4.val,v5.val,v6.val]) r692 marker692 p1.1.2.2).mpr ⟨trivial, ((readNode (k:="spec_entering_func_code_1") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.strictness_true_0).val,v6.val]) r690 marker690 i3) origin.2).2.1, trivial⟩))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.true_0) v4 v5 v6) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.spec_entering_func_code_1_6 v2 v3 v4 v5 (@F.strictness_false_0) v6).val.ok = true := entry.2.2
    have p2 : Post base (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.false_0) v4 (F.prealloc_global_0) v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.false_0) v4 (F.prealloc_global_0) v6) v7) := ⟨origin.1, (.inl ((node (k:="spec_entering_func_code_3") (xs:=[v2.val,v3.val,(@F.false_0).val,v4.val,(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_global_0))).val,v6.val]) r692 marker692 p2.1.2.2).mpr ⟨trivial, ((readNode (k:="spec_entering_func_code_1") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.strictness_false_0).val,v6.val]) r690 marker690 i3) origin.2).2.1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.false_0) v4 (F.prealloc_global_0) v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry _result origin prior => by
    have i3 : (@F.spec_entering_func_code_1_6 v2 v3 v4 v5 (@F.strictness_false_0) v7).val.ok = true := entry.2.2
    have p2 : Post base (.expr v0 v1 (F.spec_to_object_1 v5) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_object_1 v5) v6) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v5.val]) r894 marker894))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_object_1 v5) v6) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_entering_func_code_2_5 v2 v3 v4 v6 v7) v8) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_entering_func_code_2_5 v2 v3 v4 v6 v7) v8) := ⟨origin.1, (.inl ((node (k:="spec_entering_func_code_2") (xs:=[v2.val,v3.val,v4.val,v6.val,v7.val]) r691 marker691 p3.1.2.2).mpr ⟨fun _ => d2, ((readNode (k:="spec_entering_func_code_1") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.strictness_false_0).val,v7.val]) r690 marker690 i3) origin.2).2.1, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_entering_func_code_2_5 v2 v3 v4 v6 v7) v8) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_entering_func_code_2_5 v3 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_entering_func_code_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3)))))).mp (availableSlot ((readNode (k:="spec_entering_func_code_2") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val]) r691 marker691 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_entering_func_code_2" [v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3))))))
    have p1 : Post base (.expr v0 v2 (F.spec_entering_func_code_3_6 v3 v4 (F.strictness_false_0) v5 v6 v7) v8) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.spec_entering_func_code_3_6 v3 v4 (F.strictness_false_0) v5 v6 v7) v8) := ⟨z3, (.inl ((node (k:="spec_entering_func_code_3") (xs:=[v3.val,v4.val,(@F.strictness_false_0).val,v5.val,v6.val,v7.val]) r692 marker692 p1.1.2.2).mpr ⟨trivial, ((readNode (k:="spec_entering_func_code_2") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val]) r691 marker691 i3) origin.2).2.1, trivial⟩))⟩
    have d1 : Return base (.expr v0 v2 (F.spec_entering_func_code_3_6 v3 v4 (F.strictness_false_0) v5 v6 v7) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_entering_func_code_1_6 v2 v3 v4 (@F.value_object_1 v5) (@F.strictness_false_0) v6).val.ok = true := entry.2.2
    have p1 : Post base (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.strictness_false_0) v4 v5 v6) v7) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.strictness_false_0) v4 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="spec_entering_func_code_3") (xs:=[v2.val,v3.val,(@F.strictness_false_0).val,v4.val,(@F.value_object_1 v5).val,v6.val]) r692 marker692 p1.1.2.2).mpr ⟨trivial, ((readNode (k:="spec_entering_func_code_1") (xs:=[v2.val,v3.val,v4.val,(@F.value_object_1 v5).val,(@F.strictness_false_0).val,v6.val]) r690 marker690 i3) origin.2).2.1, trivial⟩))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_entering_func_code_3_6 v2 v3 (F.strictness_false_0) v4 v5 v6) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 v7 v8 v9 v10 v11 v12 v13 g1 g2 _g3 entry _result origin prior => by
    have i3 : (@F.spec_entering_func_code_3_6 v6 v7 v8 v9 v10 v12).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := unpack v0 v1 (@F.lexical_env_alloc_decl_2 v4 v11) g2 (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v4 (Stored.stateFits v4 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1))))); exact (@total_lexical_env_alloc_decl_2 v4 v11 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))) (first (inputs "Some" [v11.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))))))) (by rw [widthState v4 (Stored.stateFits v4 (first (rest (inputs "object_method" [(@F.object_scope__0).val,v4.val,v6.val,(@F.Some_1 (.seq .t_env_loc) v11).val] (positive g1)))))]; decide) w_0_0 w_0_1).2)) (Reach.declarative v4 v11 origin.1)
    have p4 : Post base (.expr v1 v2 (F.spec_binding_inst_4 (F.codetype_func_0) (F.Some_1 v6) (F.funcbody_prog_1 v9) v7) v3) := firstChild prior
    have h4 : Entry base (.expr v1 v2 (F.spec_binding_inst_4 (F.codetype_func_0) (F.Some_1 v6) (F.funcbody_prog_1 v9) v7) v3) := ⟨z3, (.inl (neutral (k:="spec_binding_inst") (xs:=[(@F.codetype_func_0).val,(@F.Some_1 .t_object_loc v6).val,(@F.funcbody_prog_1 v9).val,v7.val]) r512 marker512))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_binding_inst_4 (F.codetype_func_0) (F.Some_1 v6) (F.funcbody_prog_1 v9) v7) v3) := p4.2.2 h4
    have p5 : Post base (.expr v1 v2 (F.spec_entering_func_code_4_2 v3 v12) v13) := later prior
    have h5 : Entry base (.expr v1 v2 (F.spec_entering_func_code_4_2 v3 v12) v13) := ⟨z3, (.inl ((node (k:="spec_entering_func_code_4") (xs:=[v3.val,v12.val]) r693 marker693 p5.1.2.2).mpr ⟨fun _ => d4, ((readNode (k:="spec_entering_func_code_3") (xs:=[v6.val,v7.val,v8.val,v9.val,v10.val,v12.val]) r692 marker692 i3) origin.2).2.1, trivial⟩))⟩
    have d5 : Return base (.expr v1 v2 (F.spec_entering_func_code_4_2 v3 v12) v13) := p5.2.2 h5
    exact ⟨d5, twoMore h4 h5⟩)
  step

theorem transferFamily19 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : T) (step : Execution.Family19 cfg g xs) : Transfer base g xs :=
  Execution.Family19.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 entry _result origin prior => by
    have i3 : (@F.spec_entering_func_code_4_2 (@F.out_void_1 v1) v3).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outVoid v1 (Site.first (Site.inputs "spec_entering_func_code_4" [(@F.out_void_1 v1).val,v3.val] i3))).mp (availableSlot ((readNode (k:="spec_entering_func_code_4") (xs:=[(@F.out_void_1 v1).val,v3.val]) r693 marker693 i3) origin.2).1 (Site.first (Site.inputs "spec_entering_func_code_4" [(@F.out_void_1 v1).val,v3.val] i3)))
    have p1 : Post base (.expr v1 v2 v3 v4) := firstChild prior
    have h1 : Entry base (.expr v1 v2 v3 v4) := ⟨z3, (.inl ((readNode (k:="spec_entering_func_code_4") (xs:=[(@F.out_void_1 v1).val,v3.val]) r693 marker693 i3) origin.2).2.1)⟩
    have d1 : Return base (.expr v1 v2 v3 v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 _v3 _v4 _entry result origin _prior => by
    exact ⟨((Reach.outVoid v0 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 v7 v8 v9 v10 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v2 v3 (F.spec_env_record_has_binding_2 v5 v6) v9) := firstChild prior
    have h2 : Entry base (.expr v2 v3 (F.spec_env_record_has_binding_2 v5 v6) v9) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_has_binding") (xs:=[v5.val,v6.val]) r706 marker706))⟩
    have d2 : Return base (.expr v2 v3 (F.spec_env_record_has_binding_2 v5 v6) v9) := p2.2.2 h2
    have p3 : Post base (.expr v2 v3 (F.spec_binding_inst_formal_params_1_7 v1 v5 v6 v7 v8 v0 v9) v10) := later prior
    have h3 : Entry base (.expr v2 v3 (F.spec_binding_inst_formal_params_1_7 v1 v5 v6 v7 v8 v0 v9) v10) := ⟨origin.1, (.inl ((node (k:="spec_binding_inst_formal_params_1") (xs:=[v1.val,v5.val,v6.val,v7.val,v8.val,v0.val,v9.val]) r525 marker525 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v2 v3 (F.spec_binding_inst_formal_params_1_7 v1 v5 v6 v7 v8 v0 v9) v10) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_formal_params_1_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_formal_params_1") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r525 marker525 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))
    have p1 : Post base (.expr v1 v2 (F.spec_env_record_create_mutable_binding_3 v4 v5 (F.None_0)) v10) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_env_record_create_mutable_binding_3 v4 v5 (F.None_0)) v10) := ⟨z3, (.inl (neutral (k:="spec_env_record_create_mutable_binding") (xs:=[v4.val,v5.val,(@F.None_0 .t_bool).val]) r695 marker695))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_env_record_create_mutable_binding_3 v4 v5 (F.None_0)) v10) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_binding_inst_formal_params_2_7 v3 v4 v5 v6 v7 v8 v10) v9) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_binding_inst_formal_params_2_7 v3 v4 v5 v6 v7 v8 v10) v9) := ⟨z3, (.inl ((node (k:="spec_binding_inst_formal_params_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,v10.val]) r526 marker526 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_binding_inst_formal_params_2_7 v3 v4 v5 v6 v7 v8 v10) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_formal_params_2_7 v3 v4 v5 v6 v7 v8 (@F.out_void_1 v1)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outVoid v1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_formal_params_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v1).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_formal_params_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v1).val]) r526 marker526 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_formal_params_2" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v1).val] i3)))))))))
    have p1 : Post base (.expr v1 v2 (F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8) v9) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8) v9) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_formal_params_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r527 marker527))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8) v9) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_formal_params_1_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_formal_params_1") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r525 marker525 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_formal_params_1" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))
    have p1 : Post base (.expr v1 v2 (F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8) v9) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8) v9) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_formal_params_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r527 marker527))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_binding_inst_formal_params_3_6 v3 v4 v5 v6 v7 v8) v9) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _entry _result origin prior => by
    have p1 : Post base (.expr v1 v2 (F.spec_env_record_set_mutable_binding_4 v4 v5 v8 v7) v0) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_env_record_set_mutable_binding_4 v4 v5 v8 v7) v0) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_set_mutable_binding") (xs:=[v4.val,v5.val,v8.val,v7.val]) r711 marker711))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_env_record_set_mutable_binding_4 v4 v5 v8 v7) v0) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_binding_inst_formal_params_4_5 v3 v4 v6 v7 v0) v9) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_binding_inst_formal_params_4_5 v3 v4 v6 v7 v0) v9) := ⟨origin.1, (.inl ((node (k:="spec_binding_inst_formal_params_4") (xs:=[v3.val,v4.val,v6.val,v7.val,v0.val]) r528 marker528 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_binding_inst_formal_params_4_5 v3 v4 v6 v7 v0) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_formal_params_4_5 v3 v4 v5 v6 (@F.out_void_1 v1)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outVoid v1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_formal_params_4" [v3.val,v4.val,v5.val,v6.val,(@F.out_void_1 v1).val] i3))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_formal_params_4") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.out_void_1 v1).val]) r528 marker528 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_formal_params_4" [v3.val,v4.val,v5.val,v6.val,(@F.out_void_1 v1).val] i3)))))))
    have p1 : Post base (.expr v1 v2 (F.spec_binding_inst_formal_params_4 v3 v4 v5 v6) v7) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_binding_inst_formal_params_4 v3 v4 v5 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_formal_params") (xs:=[v3.val,v4.val,v5.val,v6.val]) r524 marker524))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_binding_inst_formal_params_4 v3 v4 v5 v6) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 _v2 _v3 _v4 _entry result origin _prior => by
    exact ⟨((Reach.outVoid v1 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v1 v2 (F.spec_creating_function_object_4 (F.funcdecl_parameters_1 v4) (F.funcdecl_body_1 v4) (F.execution_ctx_variable_env_1 v2) v0) v8) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_creating_function_object_4 (F.funcdecl_parameters_1 v4) (F.funcdecl_body_1 v4) (F.execution_ctx_variable_env_1 v2) v0) v8) := ⟨origin.1, (.inl (neutral (k:="spec_creating_function_object") (xs:=[(@F.funcdecl_parameters_1 v4).val,(@F.funcdecl_body_1 v4).val,(@F.execution_ctx_variable_env_1 v2).val,v0.val]) r678 marker678))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_creating_function_object_4 (F.funcdecl_parameters_1 v4) (F.funcdecl_body_1 v4) (F.execution_ctx_variable_env_1 v2) v0) v8) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_binding_inst_function_decls_1_6 v3 v4 v5 v6 v7 v8) v9) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_binding_inst_function_decls_1_6 v3 v4 v5 v6 v7 v8) v9) := ⟨origin.1, (.inl ((node (k:="spec_binding_inst_function_decls_1") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r530 marker530 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_binding_inst_function_decls_1_6 v3 v4 v5 v6 v7 v8) v9) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 v10 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_function_decls_1_6 v1 v5 v6 v7 v9 (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8))))).val.ok = true := entry.2.2
    have z3 : Retains base v3.val := (Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_1" [v1.val,v5.val,v6.val,v7.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_function_decls_1") (xs:=[v1.val,v5.val,v6.val,v7.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val]) r530 marker530 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_1" [v1.val,v5.val,v6.val,v7.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v8)))).val] i3))))))))
    have p1 : Post base (.expr v3 v4 (F.spec_env_record_has_binding_2 v1 (F.funcdecl_name_1 v5)) v0) := firstChild prior
    have h1 : Entry base (.expr v3 v4 (F.spec_env_record_has_binding_2 v1 (F.funcdecl_name_1 v5)) v0) := ⟨z3, (.inl (neutral (k:="spec_env_record_has_binding") (xs:=[v1.val,(@F.funcdecl_name_1 v5).val]) r706 marker706))⟩
    have d1 : Return base (.expr v3 v4 (F.spec_env_record_has_binding_2 v1 (F.funcdecl_name_1 v5)) v0) := p1.2.2 h1
    have p2 : Post base (.expr v3 v4 (F.spec_binding_inst_function_decls_2_7 v1 v5 v6 v7 v8 v9 v0) v10) := later prior
    have h2 : Entry base (.expr v3 v4 (F.spec_binding_inst_function_decls_2_7 v1 v5 v6 v7 v8 v9 v0) v10) := ⟨z3, (.inl ((node (k:="spec_binding_inst_function_decls_2") (xs:=[v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,v0.val]) r531 marker531 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v3 v4 (F.spec_binding_inst_function_decls_2_7 v1 v5 v6 v7 v8 v9 v0) v10) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 v10 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_function_decls_2_7 v1 v5 v6 v7 v8 v9 (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v3.val := (Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_2" [v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_function_decls_2") (xs:=[v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r531 marker531 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_2" [v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))
    have p1 : Post base (.expr v3 v4 (F.spec_env_record_create_mutable_binding_3 v1 (F.funcdecl_name_1 v5) (F.Some_1 v9)) v0) := firstChild prior
    have h1 : Entry base (.expr v3 v4 (F.spec_env_record_create_mutable_binding_3 v1 (F.funcdecl_name_1 v5) (F.Some_1 v9)) v0) := ⟨z3, (.inl (neutral (k:="spec_env_record_create_mutable_binding") (xs:=[v1.val,(@F.funcdecl_name_1 v5).val,(@F.Some_1 .t_bool v9).val]) r695 marker695))⟩
    have d1 : Return base (.expr v3 v4 (F.spec_env_record_create_mutable_binding_3 v1 (F.funcdecl_name_1 v5) (F.Some_1 v9)) v0) := p1.2.2 h1
    have p2 : Post base (.expr v3 v4 (F.spec_binding_inst_function_decls_4_7 v1 v5 v6 v7 v8 v9 v0) v10) := later prior
    have h2 : Entry base (.expr v3 v4 (F.spec_binding_inst_function_decls_4_7 v1 v5 v6 v7 v8 v9 v0) v10) := ⟨z3, (.inl ((node (k:="spec_binding_inst_function_decls_4") (xs:=[v1.val,v5.val,v6.val,v7.val,v8.val,v9.val,v0.val]) r534 marker534 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v3 v4 (F.spec_binding_inst_function_decls_4_7 v1 v5 v6 v7 v8 v9 v0) v10) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_function_decls_2_7 (@F.env_loc_global_env_record_0) v3 v4 v5 v6 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_2" [(@F.env_loc_global_env_record_0).val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_function_decls_2") (xs:=[(@F.env_loc_global_env_record_0).val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r531 marker531 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_2" [(@F.env_loc_global_env_record_0).val,v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))
    have p1 : Post base (.spec v1 v2 (F.spec_object_get_prop_2 (F.prealloc_global_0) (F.funcdecl_name_1 v3)) v8) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_object_get_prop_2 (F.prealloc_global_0) (F.funcdecl_name_1 v3)) v8) := ⟨z3, (.inl (neutral (k:="spec_object_get_prop") (xs:=[(show E .t_object_loc from (@F.prealloc_global_0)).val,(@F.funcdecl_name_1 v3).val]) r835 marker835))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_object_get_prop_2 (F.prealloc_global_0) (F.funcdecl_name_1 v3)) v8) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v7 v8) v9) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v7 v8) v9) := ⟨z3, (.inl ((node (k:="spec_binding_inst_function_decls_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r532 marker532 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v7 v8) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v7 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_some_1 v8) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_function_decls_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val]) r532 marker532 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3))))))))
    have p3 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 (F.prealloc_global_0) (F.funcdecl_name_1 v3) v9 (F.true_0)) v10) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 (F.prealloc_global_0) (F.funcdecl_name_1 v3) v9 (F.true_0)) v10) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[(show E .t_object_loc from (@F.prealloc_global_0)).val,(@F.funcdecl_name_1 v3).val,v9.val,(@F.true_0).val]) r788 marker788))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 (F.prealloc_global_0) (F.funcdecl_name_1 v3) v9 (F.true_0)) v10) := p3.2.2 h3
    have p4 : Post base (.expr v1 v2 (F.spec_binding_inst_function_decls_4_7 (F.env_loc_global_env_record_0) v3 v4 v5 v6 v7 v10) v11) := later prior
    have h4 : Entry base (.expr v1 v2 (F.spec_binding_inst_function_decls_4_7 (F.env_loc_global_env_record_0) v3 v4 v5 v6 v7 v10) v11) := ⟨z3, (.inl ((node (k:="spec_binding_inst_function_decls_4") (xs:=[(@F.env_loc_global_env_record_0).val,v3.val,v4.val,v5.val,v6.val,v7.val,v10.val]) r534 marker534 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_binding_inst_function_decls_4_7 (F.env_loc_global_env_record_0) v3 v4 v5 v6 v7 v10) v11) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_function_decls_4_7 v3 v4 v5 v6 v7 v8 (@F.out_ter_2 v1 (@F.res_normal_1 v9))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v9) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_4" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 v9)).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_function_decls_4") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 v9)).val]) r534 marker534 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_4" [v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v1 (@F.res_normal_1 v9)).val] i3)))))))))
    have p1 : Post base (.expr v1 v2 (F.spec_binding_inst_function_decls_5_6 v3 v4 v5 v6 v7 v8) v10) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_binding_inst_function_decls_5_6 v3 v4 v5 v6 v7 v8) v10) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_function_decls_5") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r535 marker535))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_binding_inst_function_decls_5_6 v3 v4 v5 v6 v7 v8) v10) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_function_decls_3_6 v3 v4 v5 v6 v8 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v7))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_some_1 v7) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v8.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v7)).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_function_decls_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v8.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v7)).val]) r532 marker532 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_3" [v3.val,v4.val,v5.val,v6.val,v8.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v7)).val] i3))))))))
    have p2 : Post base (.expr v1 v2 (F.spec_binding_inst_function_decls_3a_6 v3 v4 v5 v6 v8 v7) v9) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_binding_inst_function_decls_3a_6 v3 v4 v5 v6 v8 v7) v9) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_function_decls_3a") (xs:=[v3.val,v4.val,v5.val,v6.val,v8.val,(@F.full_descriptor_some_1 v7).val]) r533 marker533))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_binding_inst_function_decls_3a_6 v3 v4 v5 v6 v8 v7) v9) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 _v4 _v5 _v6 _v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v8) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_binding_inst_function_decls_5_6 (F.env_loc_global_env_record_0) v2 v3 v4 v5 v7) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_binding_inst_function_decls_5_6 (F.env_loc_global_env_record_0) v2 v3 v4 v5 v7) v8) := ⟨origin.1, (.inl (neutral (k:="spec_binding_inst_function_decls_5") (xs:=[(@F.env_loc_global_env_record_0).val,v2.val,v3.val,v4.val,v5.val,v7.val]) r535 marker535))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_binding_inst_function_decls_5_6 (F.env_loc_global_env_record_0) v2 v3 v4 v5 v7) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_function_decls_2_7 v0 v4 v5 v6 v7 v8 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outState v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_2" [v0.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_function_decls_2") (xs:=[v0.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r531 marker531 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_2" [v0.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))
    have p2 : Post base (.expr v2 v3 (F.spec_binding_inst_function_decls_5_6 v0 v4 v5 v6 v7 v8) v9) := firstChild prior
    have h2 : Entry base (.expr v2 v3 (F.spec_binding_inst_function_decls_5_6 v0 v4 v5 v6 v7 v8) v9) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_function_decls_5") (xs:=[v0.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r535 marker535))⟩
    have d2 : Return base (.expr v2 v3 (F.spec_binding_inst_function_decls_5_6 v0 v4 v5 v6 v7 v8) v9) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _entry _result origin prior => by
    have p1 : Post base (.expr v2 v3 (F.spec_env_record_set_mutable_binding_4 v1 (F.funcdecl_name_1 v4) (F.value_object_1 v7) v6) v0) := firstChild prior
    have h1 : Entry base (.expr v2 v3 (F.spec_env_record_set_mutable_binding_4 v1 (F.funcdecl_name_1 v4) (F.value_object_1 v7) v6) v0) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_set_mutable_binding") (xs:=[v1.val,(@F.funcdecl_name_1 v4).val,(@F.value_object_1 v7).val,v6.val]) r711 marker711))⟩
    have d1 : Return base (.expr v2 v3 (F.spec_env_record_set_mutable_binding_4 v1 (F.funcdecl_name_1 v4) (F.value_object_1 v7) v6) v0) := p1.2.2 h1
    have p2 : Post base (.expr v2 v3 (F.spec_binding_inst_function_decls_6_5 v1 v5 v6 v8 v0) v9) := later prior
    have h2 : Entry base (.expr v2 v3 (F.spec_binding_inst_function_decls_6_5 v1 v5 v6 v8 v0) v9) := ⟨origin.1, (.inl ((node (k:="spec_binding_inst_function_decls_6") (xs:=[v1.val,v5.val,v6.val,v8.val,v0.val]) r536 marker536 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v2 v3 (F.spec_binding_inst_function_decls_6_5 v1 v5 v6 v8 v0) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_function_decls_6_5 v0 v4 v5 v6 (@F.out_void_1 v2)).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outVoid v2 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_6" [v0.val,v4.val,v5.val,v6.val,(@F.out_void_1 v2).val] i3))))))).mp (availableSlot ((readNode (k:="spec_binding_inst_function_decls_6") (xs:=[v0.val,v4.val,v5.val,v6.val,(@F.out_void_1 v2).val]) r536 marker536 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_binding_inst_function_decls_6" [v0.val,v4.val,v5.val,v6.val,(@F.out_void_1 v2).val] i3)))))))
    have p1 : Post base (.expr v2 v3 (F.spec_binding_inst_function_decls_4 v0 v4 v5 v6) v7) := firstChild prior
    have h1 : Entry base (.expr v2 v3 (F.spec_binding_inst_function_decls_4 v0 v4 v5 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_binding_inst_function_decls") (xs:=[v0.val,v4.val,v5.val,v6.val]) r529 marker529))⟩
    have d1 : Return base (.expr v2 v3 (F.spec_binding_inst_function_decls_4 v0 v4 v5 v6) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.expr v3 v4 (F.spec_create_arguments_object_5 v5 v6 v7 (F.execution_ctx_variable_env_1 v4) v0) v1) := firstChild prior
    have h1 : Entry base (.expr v3 v4 (F.spec_create_arguments_object_5 v5 v6 v7 (F.execution_ctx_variable_env_1 v4) v0) v1) := ⟨origin.1, (.inl (neutral (k:="spec_create_arguments_object") (xs:=[v5.val,v6.val,v7.val,(@F.execution_ctx_variable_env_1 v4).val,v0.val]) r672 marker672))⟩
    have d1 : Return base (.expr v3 v4 (F.spec_create_arguments_object_5 v5 v6 v7 (F.execution_ctx_variable_env_1 v4) v0) v1) := p1.2.2 h1
    have p2 : Post base (.expr v3 v4 (F.spec_binding_inst_arg_obj_1_3 v2 v0 v1) v8) := later prior
    have h2 : Entry base (.expr v3 v4 (F.spec_binding_inst_arg_obj_1_3 v2 v0 v1) v8) := ⟨origin.1, (.inl ((node (k:="spec_binding_inst_arg_obj_1") (xs:=[v2.val,v0.val,v1.val]) r522 marker522 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v3 v4 (F.spec_binding_inst_arg_obj_1_3 v2 v0 v1) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_arg_obj_1_3 v1 (@F.true_0) (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))))).val.ok = true := entry.2.2
    have z3 : Retains base v3.val := (Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_binding_inst_arg_obj_1" [v1.val,(@F.true_0).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3))))).mp (availableSlot ((readNode (k:="spec_binding_inst_arg_obj_1") (xs:=[v1.val,(@F.true_0).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val]) r522 marker522 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_binding_inst_arg_obj_1" [v1.val,(@F.true_0).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val] i3)))))
    have p1 : Post base (.expr v3 v4 (F.spec_env_record_create_immutable_binding_2 v1 (F.lit19)) v0) := firstChild prior
    have h1 : Entry base (.expr v3 v4 (F.spec_env_record_create_immutable_binding_2 v1 (F.lit19)) v0) := ⟨z3, (.inl (neutral (k:="spec_env_record_create_immutable_binding") (xs:=[v1.val,(@F.lit19).val]) r694 marker694))⟩
    have d1 : Return base (.expr v3 v4 (F.spec_env_record_create_immutable_binding_2 v1 (F.lit19)) v0) := p1.2.2 h1
    have p2 : Post base (.expr v3 v4 (F.spec_binding_inst_arg_obj_2_3 v1 v5 v0) v6) := later prior
    have h2 : Entry base (.expr v3 v4 (F.spec_binding_inst_arg_obj_2_3 v1 v5 v0) v6) := ⟨z3, (.inl ((node (k:="spec_binding_inst_arg_obj_2") (xs:=[v1.val,v5.val,v0.val]) r523 marker523 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v3 v4 (F.spec_binding_inst_arg_obj_2_3 v1 v5 v0) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_binding_inst_arg_obj_2_3 v0 v4 (@F.out_void_1 v2)).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outVoid v2 (Site.first (Site.rest (Site.rest (Site.inputs "spec_binding_inst_arg_obj_2" [v0.val,v4.val,(@F.out_void_1 v2).val] i3))))).mp (availableSlot ((readNode (k:="spec_binding_inst_arg_obj_2") (xs:=[v0.val,v4.val,(@F.out_void_1 v2).val]) r523 marker523 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_binding_inst_arg_obj_2" [v0.val,v4.val,(@F.out_void_1 v2).val] i3)))))
    have p1 : Post base (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v0 (F.lit19) (F.value_object_1 v4)) v5) := firstChild prior
    have h1 : Entry base (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v0 (F.lit19) (F.value_object_1 v4)) v5) := ⟨z3, (.inl (neutral (k:="spec_env_record_initialize_immutable_binding") (xs:=[v0.val,(@F.lit19).val,(@F.value_object_1 v4).val]) r710 marker710))⟩
    have d1 : Return base (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v0 (F.lit19) (F.value_object_1 v4)) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  step

end JsProof.JSCert.Typed.Reach
