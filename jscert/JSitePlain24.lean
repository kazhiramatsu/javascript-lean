import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily24 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family24 cfg g xs) : Transfer g xs :=
  Execution.Family24.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 _v2 v3 _g1 _g2 entry before _prior => by
    have i3 : (@F.spec_call_global_eval_3_1 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 v3).val] := projected (k:="spec_call_global_eval_3") (xs:=[(@F.out_ter_2 v1 v3).val]) r601 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_out_ter_2 v1 v3 (first (inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3)) z3.1
    have z9 : Free (@F.undef_0).val := bounded_prim (@F.undef_0) (@total_undef_0).2
    have z10 : Free (@F.value_prim_1 (@F.undef_0)).val := @make_value_prim_1 (@F.undef_0) z9
    have z11 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) z10
    have z12 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) z11
    have z13 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) z4.1 z12
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (first (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, z13⟩, noMore⟩)
  (fun _v0 v1 _v2 v3 _g1 entry before _prior => by
    have i3 : (@F.spec_call_global_eval_3_1 (@F.out_ter_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 v3).val] := projected (k:="spec_call_global_eval_3") (xs:=[(@F.out_ter_2 v1 v3).val]) r601 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_out_ter_2 v1 v3 (first (inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3)) z3.1
    have z7 : Free (@F.res_value_1 v3).val := @make_res_value_1 v3 z4.2.1
    have z8 : Free (@F.res_throw_1 (@F.res_value_1 v3)).val := @make_res_throw_1 (@F.res_value_1 v3) z7
    have z9 : Free (@F.out_ter_2 v1 (@F.res_throw_1 (@F.res_value_1 v3))).val := @make_out_ter_2 v1 (@F.res_throw_1 (@F.res_value_1 v3)) z4.1 z8
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_throw_1 (@F.res_value_1 v3)) (first (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3)))) (@total_res_throw_1 (@F.res_value_1 v3) (by exact (@total_res_value_1 v3 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3))))) (by rw [widthRes v3 (Stored.resFits v3 (first (rest (inputs "out_ter" [v1.val,v3.val] (first (inputs "spec_call_global_eval_3" [(@F.out_ter_2 v1 v3).val] i3))))))]; decide)).2)).2).2, z9⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_global_is_nan_0) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_global_is_nan_0).val,v5.val,v6.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_global_is_nan_0).val,v5.val,v6.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_to_number_1 v2).val := assembled (k:="spec_to_number") (xs:=[v2.val]) r891 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_number_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    have z10 : Free (@F.spec_call_global_is_nan_1_1 v4).val := assembled (k:="spec_call_global_is_nan_1") (xs:=[v4.val]) r603 ⟨z9, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_call_global_is_nan_1_1 v4) v3) := ⟨⟨i1, i2, (@total_spec_call_global_is_nan_1_1 v4 d2).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d3 : v3.val.ok = true := (later prior h3).1
    have z13 : Free v3.val := (later prior h3).2
    exact ⟨⟨d3, z13⟩, twoMore h2 h3⟩)
  (fun v0 _v1 _v2 v3 v4 g1 entry before _prior => by
    have i3 : (@F.spec_call_global_is_nan_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] := projected (k:="spec_call_global_is_nan_1") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val]) r603 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))).val] := @expose_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (first (inputs "spec_call_global_is_nan_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] i3)) z3.1
    have z12 : Free (@F.prim_bool_1 v3).val := bounded_prim (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (transfer g1 (alternatives (v4 = (F.JsNumber_nan_0)) (@F.true_0) (@F.false_0) (@total_true_0).2 (@total_false_0).2))).2
    have z13 : Free (@F.value_prim_1 (@F.prim_bool_1 v3)).val := @make_value_prim_1 (@F.prim_bool_1 v3) z12
    have z14 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) z13
    have z15 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) z14
    have z16 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) z4.1 z15
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) (first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))).val] (first (inputs "spec_call_global_is_nan_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (@total_value_prim_1 (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (transfer g1 (alternatives (v4 = (F.JsNumber_nan_0)) (@F.true_0) (@F.false_0) (@total_true_0).2 (@total_false_0).2))).2).2).2).2).2, z16⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_global_is_finite_0) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_global_is_finite_0).val,v5.val,v6.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_global_is_finite_0).val,v5.val,v6.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v6 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_to_number_1 v2).val := assembled (k:="spec_to_number") (xs:=[v2.val]) r891 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_number_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    have z10 : Free (@F.spec_call_global_is_finite_1_1 v4).val := assembled (k:="spec_call_global_is_finite_1") (xs:=[v4.val]) r602 ⟨z9, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_call_global_is_finite_1_1 v4) v3) := ⟨⟨i1, i2, (@total_spec_call_global_is_finite_1_1 v4 d2).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d3 : v3.val.ok = true := (later prior h3).1
    have z13 : Free v3.val := (later prior h3).2
    exact ⟨⟨d3, z13⟩, twoMore h2 h3⟩)
  (fun v0 _v1 _v2 v3 v4 g1 entry before _prior => by
    have i3 : (@F.spec_call_global_is_finite_1_1 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] := projected (k:="spec_call_global_is_finite_1") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val]) r602 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))).val] := @expose_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (first (inputs "spec_call_global_is_finite_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] i3)) z3.1
    have z12 : Free (@F.prim_bool_1 v3).val := bounded_prim (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (transfer g1 (alternatives ((v4 = (F.JsNumber_nan_0)) ∨ ((v4 = (F.JsNumber_infinity_0)) ∨ (v4 = (F.JsNumber_neg_infinity_0)))) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2
    have z13 : Free (@F.value_prim_1 (@F.prim_bool_1 v3)).val := @make_value_prim_1 (@F.prim_bool_1 v3) z12
    have z14 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) z13
    have z15 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) z14
    have z16 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) z4.1 z15
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) (first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))).val] (first (inputs "spec_call_global_is_finite_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (@total_value_prim_1 (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (transfer g1 (alternatives ((v4 = (F.JsNumber_nan_0)) ∨ ((v4 = (F.JsNumber_infinity_0)) ∨ (v4 = (F.JsNumber_neg_infinity_0)))) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2).2).2).2).2, z16⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_0).val,v2.val,v3.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_0).val,v2.val,v3.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val := fromArgs v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v4.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v4 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_object_call_1_2 v4 v3).val := assembled (k:="spec_call_object_call_1") (xs:=[v4.val,v3.val]) r604 ⟨z5.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_call_1_2 v4 v3) v5) := ⟨⟨i1, i2, (@total_spec_call_object_call_1_2 v4 v3 (first (inputs "::" [v4.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (positive g1)))))) (first (inputs "arguments_from" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (positive g1)))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z9 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_call_1_2 v2 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v4.val] := projected (k:="spec_call_object_call_1") (xs:=[v2.val,v4.val]) r604 i3 before.2.2
    have z4 : Free (@F.prealloc_object_0).val := bounded_prealloc (@F.prealloc_object_0) (@total_prealloc_object_0).2
    have z5 : Free (@F.spec_construct_prealloc_2 (@F.prealloc_object_0) v4).val := assembled (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_object_0).val,v4.val]) r666 ⟨z4, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) v4) v3) := ⟨⟨i1, i2, (@total_spec_construct_prealloc_2 (@F.prealloc_object_0) v4 (@total_prealloc_object_0).2 (first (rest (inputs "spec_call_object_call_1" [v2.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_call_1_2 v2 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v4.val] := projected (k:="spec_call_object_call_1") (xs:=[v2.val,v4.val]) r604 i3 before.2.2
    have z4 : Free (@F.spec_to_object_1 v2).val := assembled (k:="spec_to_object") (xs:=[v2.val]) r894 ⟨z3.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_object_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_to_object_1 v2 (first (inputs "spec_call_object_call_1" [v2.val,v4.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z7 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z7⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_prealloc_2 (@F.prealloc_object_0) v2).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_0).val,v2.val] := projected (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_object_0).val,v2.val]) r666 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val := fromArgs v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) g1 z3.2.1
    have z5 : FreeList [v3.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v3 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_object_new_1_1 v3).val := assembled (k:="spec_call_object_new_1") (xs:=[v3.val]) r636 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_new_1_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_call_object_new_1_1 v3 (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 _v1 v2 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_call_object_new_1_1 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="spec_call_object_new_1") (xs:=[v2.val]) r636 i3 before.2.2
    have z6 : Free (@F.resvalue_value_1 v2).val := @make_resvalue_value_1 v2 z3.1
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 v2)).val := @make_res_normal_1 (@F.resvalue_value_1 v2) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v2) (@total_resvalue_value_1 v2 (first (inputs "spec_call_object_new_1" [v2.val] i3))).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 _v3 v4 _g1 _g2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_new_1_1 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="spec_call_object_new_1") (xs:=[v2.val]) r636 i3 before.2.2
    have z6 : Free (@F.spec_to_object_1 v2).val := assembled (k:="spec_to_object") (xs:=[v2.val]) r894 ⟨z3.1, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_object_1 v2 (first (inputs "spec_call_object_new_1" [v2.val] i3))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d3 : v4.val.ok = true := (firstChild prior h3).1
    have z9 : Free v4.val := (firstChild prior h3).2
    exact ⟨⟨d3, z9⟩, oneMore h3⟩)
  (fun v0 _v1 _v2 v3 v4 v5 _g1 g2 g3 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.lit12).val := bounded_string (@F.lit12) (@total_lit12).2
    have z5 : Free (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12)).val := @make_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) z4
    have z6 : Free v3.val := moved g2 z5
    have z7 : Free (@F.object_alloc_2 v0 v3).val := @make_object_alloc_2 v0 v3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v3 i1 (transfer g2 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2 (@total_lit12).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2) before.1 z6
    have z8 : Free (@F.sym42 .t_object_loc .t_state v4 v5).val := moved g3 z7
    have z9 : FreeList [v4.val,v5.val] := projected (k:=",") (xs:=[v4.val,v5.val]) r42 (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v3 i1 (transfer g2 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2 (@total_lit12).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2)) z8
    have z10 : Free (@F.value_object_1 v4).val := @make_value_object_1 v4 z9.1
    have z11 : Free (@F.resvalue_value_1 (@F.value_object_1 v4)).val := @make_resvalue_value_1 (@F.value_object_1 v4) z10
    have z12 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) z11
    have z13 : Free (@F.out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val := @make_out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) z9.2.1 z12
    exact ⟨⟨(@total_out_ter_2 v5 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (rest (inputs "," [v4.val,v5.val] (transfer g3 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v3 i1 (transfer g2 (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2 (@total_lit12).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2, z13⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_get_proto_of_0) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_get_proto_of_0).val,v3.val,v4.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_get_proto_of_0).val,v3.val,v4.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v4 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_object_get_proto_of_1_1 v2).val := assembled (k:="spec_call_object_get_proto_of_1") (xs:=[v2.val]) r626 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_get_proto_of_1_1 v2) v5) := ⟨⟨i1, i2, (@total_spec_call_object_get_proto_of_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v4.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z9 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 _v2 v3 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z5 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z6 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z9 : Free v3.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 _v1 v2 v3 g1 _entry before _prior => by
    have z4 : Free v3.val := objectProto v0 v2 v3 g1 before.1
    have z5 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z4
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 v3)).val := @make_res_normal_1 (@F.resvalue_value_1 v3) z5
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "object_proto" [v0.val,v2.val,v3.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (rest (inputs "object_proto" [v0.val,v2.val,v3.val] (positive g1)))))).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_get_own_prop_descriptor_0) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_get_own_prop_descriptor_0).val,v5.val,v6.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_get_own_prop_descriptor_0).val,v5.val,v6.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val := fromArgs v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] := @expose_sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) rfl (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))) z4
    have z6 : FreeList [v3.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v3 (@F.nil_0 .t_value) rfl (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1))))))) z5.2.1
    have z7 : Free (@F.spec_call_object_get_own_prop_descriptor_1_2 v2 v3).val := assembled (k:="spec_call_object_get_own_prop_descriptor_1") (xs:=[v2.val,v3.val]) r624 ⟨z5.1, z6.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_1_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_call_object_get_own_prop_descriptor_1_2 v2 v3 (first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))) (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))))))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z10 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_get_own_prop_descriptor_1_2 (@F.value_object_1 v2) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_object_1 v2).val,v3.val] := projected (k:="spec_call_object_get_own_prop_descriptor_1") (xs:=[(@F.value_object_1 v2).val,v3.val]) r624 i3 before.2.2
    have z4 : Free (@F.spec_to_string_1 v3).val := assembled (k:="spec_to_string") (xs:=[v3.val]) r898 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_string_1 v3) v5) := ⟨⟨i1, i2, (@total_spec_to_string_1 v3 (first (rest (inputs "spec_call_object_get_own_prop_descriptor_1" [(@F.value_object_1 v2).val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    have z8 : Free v2.val := bounded_object_loc v2 (Witness.total v2 rfl)
    have z9 : Free (@F.spec_call_object_get_own_prop_descriptor_2_2 v2 v5).val := assembled (k:="spec_call_object_get_own_prop_descriptor_2") (xs:=[v2.val,v5.val]) r625 ⟨z8, z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_get_own_prop_descriptor_2_2 v2 v5) v4) := ⟨⟨i1, i2, (@total_spec_call_object_get_own_prop_descriptor_2_2 v2 v5 (Witness.total v2 rfl) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z12 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_get_own_prop_descriptor_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] := projected (k:="spec_call_object_get_own_prop_descriptor_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r625 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v4)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))) z6.1
    have z8 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))) z7.1
    have z9 : Free (@F.spec_object_get_own_prop_2 v3 v4).val := assembled (k:="spec_object_get_own_prop") (xs:=[v3.val,v4.val]) r832 ⟨z3.1, z8.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_object_get_own_prop_2 v3 v4 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z12 : Free v6.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_from_descriptor_1 v6).val := assembled (k:="spec_from_descriptor") (xs:=[v6.val]) r729 ⟨z12, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_from_descriptor_1 v6) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_get_own_prop_descriptor_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_from_descriptor_1 v6 d1).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z16 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_create_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_create_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_create_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] := @expose_sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))) z4
    have z6 : FreeList [v3.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v3 (@F.nil_0 .t_value) rfl (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1))))))) z5.2.1
    have z7 : Free (@F.spec_call_object_create_1_2 v2 v3).val := assembled (k:="spec_call_object_create_1") (xs:=[v2.val,v3.val]) r605 ⟨z5.1, z6.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_create_1_2 v2 v3) v6) := ⟨⟨i1, i2, (@total_spec_call_object_create_1_2 v2 v3 (first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))) (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))))))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z10 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _gextra1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d3 : v4.val.ok = true := (firstChild prior h3).1
    have z8 : Free v4.val := (firstChild prior h3).2
    exact ⟨⟨d3, z8⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _gextra1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_create_1_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_call_object_create_1") (xs:=[v2.val,v3.val]) r605 i3 before.2.2
    have z4 : Free (@F.prealloc_object_0).val := bounded_prealloc (@F.prealloc_object_0) (@total_prealloc_object_0).2
    have z5 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z6 : Free (@F.spec_construct_prealloc_2 (@F.prealloc_object_0) (@F.nil_0 .t_value)).val := assembled (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_object_0).val,(@F.nil_0 .t_value).val]) r666 ⟨z4, z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v5) := ⟨⟨i1, i2, (@total_spec_construct_prealloc_2 (@F.prealloc_object_0) (@F.nil_0 .t_value) (@total_prealloc_object_0).2 (@total_nil_0 .t_value).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_call_object_create_2_3 v5 v2 v3).val := assembled (k:="spec_call_object_create_2") (xs:=[v5.val,v2.val,v3.val]) r606 ⟨z9, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_create_2_3 v5 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_call_object_create_2_3 v5 v2 v3 d1 (first (inputs "spec_call_object_create_1" [v2.val,v3.val] i3)) (first (rest (inputs "spec_call_object_create_1" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z13 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 g3 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_create_2_3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v7 v8).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] := projected (k:="spec_call_object_create_2") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val]) r606 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] i3)) z3.1
    have z7 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z8 : Free v4.val := objectBound v0 v3 v4 g1 z4.1
    have z9 : Free (@F.object_set_proto_2 v4 v7).val := @make_object_set_proto_2 v4 v7 z8
    have z10 : Free v5.val := moved g2 z9
    have z11 : Free (@F.object_write_3 v0 v3 v5).val := @make_object_write_3 v0 v3 v5 z4.1 z7 z10
    have z12 : Free v6.val := moved g3 z11
    have z13 : Free (@F.spec_call_object_create_3_2 v3 v8).val := assembled (k:="spec_call_object_create_3") (xs:=[v3.val,v8.val]) r607 ⟨z7, z3.2.2.1, trivial⟩
    have h4 : Ready (.expr v6 v2 (F.spec_call_object_create_3_2 v3 v8) v9) := ⟨⟨(transfer g3 (by exact (@total_object_write_3 v0 v3 v5 (first (inputs "object_binds" [v0.val,v3.val,v4.val] (positive g1))) (Witness.total v3 rfl) (transfer g2 (SiteModel.Rep.clean (prototypeRep v4 v7 (Stored.objectFits v4 (first (rest (rest (inputs "object_binds" [v0.val,v3.val,v4.val] (positive g1)))))) (first (rest (inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] i3)))))) (by rw [widthState v0 (Stored.stateFits v0 (first (inputs "object_binds" [v0.val,v3.val,v4.val] (positive g1))))]; decide)).2)), i2, (@total_spec_call_object_create_3_2 v3 v8 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_call_object_create_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v7.val,v8.val] i3))))).2⟩, ⟨z12, before.2.1, z13⟩⟩
    have d4 : v9.val.ok = true := (firstChild prior h4).1
    have z16 : Free v9.val := (firstChild prior h4).2
    exact ⟨⟨d4, z16⟩, oneMore h4⟩)
  step

theorem transferFamily25 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family25 cfg g xs) : Transfer g xs :=
  Execution.Family25.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_create_3_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_call_object_create_3") (xs:=[v2.val,v3.val]) r607 i3 before.2.2
    have z4 : Free (@F.value_object_1 v2).val := @make_value_object_1 v2 z3.1
    have z5 : Free (@F.spec_call_object_define_props_1_2 (@F.value_object_1 v2) v3).val := assembled (k:="spec_call_object_define_props_1") (xs:=[(@F.value_object_1 v2).val,v3.val]) r612 ⟨z4, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_call_object_define_props_1_2 (@F.value_object_1 v2) v3 (@total_value_object_1 v2 (Witness.total v2 rfl)).2 (first (rest (inputs "spec_call_object_create_3" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z3 : FreeList [v2.val,(@F.value_prim_1 (@F.undef_0)).val] := projected (k:="spec_call_object_create_3") (xs:=[v2.val,(@F.value_prim_1 (@F.undef_0)).val]) r607 (@total_spec_call_object_create_3_2 v2 (@F.value_prim_1 (@F.undef_0)) (Witness.total v2 rfl) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2 before.2.2
    have z5 : Free (@F.value_object_1 v2).val := @make_value_object_1 v2 z3.1
    have z6 : Free (@F.resvalue_value_1 (@F.value_object_1 v2)).val := @make_resvalue_value_1 (@F.value_object_1 v2) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_define_prop_0) v6 v7).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_define_prop_0).val,v6.val,v7.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_define_prop_0).val,v6.val,v7.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val := fromArgs v7 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] := @expose_sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))) rfl (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] (positive g1)))) z4
    have z6 : FreeList [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] := @expose_sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)) rfl (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] (positive g1))))))) z5.2.1
    have z7 : FreeList [v4.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v4 (@F.nil_0 .t_value) rfl (first (rest (inputs "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] (positive g1)))))))))) z6.2.1
    have z8 : Free (@F.spec_call_object_define_prop_1_3 v2 v3 v4).val := assembled (k:="spec_call_object_define_prop_1") (xs:=[v2.val,v3.val,v4.val]) r608 ⟨z5.1, z6.1, z7.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_define_prop_1_3 v2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_call_object_define_prop_1_3 v2 v3 v4 (first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] (positive g1)))))) (first (inputs "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] (positive g1))))))))) (first (inputs "::" [v4.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v3.val,(@F.sym47 .t_value v4 (@F.nil_0 .t_value)).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value))).val] (first (rest (inputs "arguments_from" [v7.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.sym47 .t_value v4 (@F.nil_0 .t_value)))).val] (positive g1))))))))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z11 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 _v4 v5 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z8 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_prop_1_3 (@F.value_object_1 v2) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_object_1 v2).val,v3.val,v4.val] := projected (k:="spec_call_object_define_prop_1") (xs:=[(@F.value_object_1 v2).val,v3.val,v4.val]) r608 i3 before.2.2
    have z4 : Free (@F.spec_to_string_1 v3).val := assembled (k:="spec_to_string") (xs:=[v3.val]) r898 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_string_1 v3) v5) := ⟨⟨i1, i2, (@total_spec_to_string_1 v3 (first (rest (inputs "spec_call_object_define_prop_1" [(@F.value_object_1 v2).val,v3.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    have z8 : Free v2.val := bounded_object_loc v2 (Witness.total v2 rfl)
    have z9 : Free (@F.spec_call_object_define_prop_2_3 v2 v5 v4).val := assembled (k:="spec_call_object_define_prop_2") (xs:=[v2.val,v5.val,v4.val]) r609 ⟨z8, z7, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_define_prop_2_3 v2 v5 v4) v6) := ⟨⟨i1, i2, (@total_spec_call_object_define_prop_2_3 v2 v5 v4 (Witness.total v2 rfl) d1 (first (rest (rest (inputs "spec_call_object_define_prop_1" [(@F.value_object_1 v2).val,v3.val,v4.val] i3))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_prop_2_3 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] := projected (k:="spec_call_object_define_prop_2") (xs:=[v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val]) r609 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] := @expose_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3)))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v4)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3)))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3)))))))))) z6.1
    have z8 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3)))))))))))) z7.1
    have z9 : Free (@F.spec_to_descriptor_1 v5).val := assembled (k:="spec_to_descriptor") (xs:=[v5.val]) r865 ⟨z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v2 (F.spec_to_descriptor_1 v5) v7) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3))))), i2, (@total_spec_to_descriptor_1 v5 (first (rest (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z12 : Free v7.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_call_object_define_prop_3_3 v3 v4 v7).val := assembled (k:="spec_call_object_define_prop_3") (xs:=[v3.val,v4.val,v7.val]) r610 ⟨z3.1, z8.1, z12, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.spec_call_object_define_prop_3_3 v3 v4 v7) v6) := ⟨⟨(first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3))))), i2, (@total_spec_call_object_define_prop_3_3 v3 v4 v7 (Witness.total v3 rfl) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_2" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v5.val] i3)))))))))))))) d1).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z16 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_prop_3_3 v3 v4 (@F.ret_2 .t_descriptor v0 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] := projected (k:="spec_call_object_define_prop_3") (xs:=[v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val]) r610 i3 before.2.2
    have z4 : FreeList [v0.val,v5.val] := @expose_ret_2 .t_descriptor v0 v5 (first (rest (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] i3)))) z3.2.2.1
    have z5 : Free (@F.throw_true_0).val := bounded_bool (@F.throw_true_0) (@total_throw_true_0).2
    have z6 : Free (@F.spec_object_define_own_prop_4 v3 v4 v5 (@F.throw_true_0)).val := assembled (k:="spec_object_define_own_prop") (xs:=[v3.val,v4.val,v5.val,(@F.throw_true_0).val]) r788 ⟨z3.1, z3.2.1, z4.2.1, z5, trivial⟩
    have h1 : Ready (.expr v0 v2 (F.spec_object_define_own_prop_4 v3 v4 v5 (F.throw_true_0)) v6) := ⟨⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] i3)))))), i2, (@total_spec_object_define_own_prop_4 v3 v4 v5 (@F.throw_true_0) (Witness.total v3 rfl) (first (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] i3))) (first (rest (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] i3))))))) (@total_throw_true_0).2).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z9 : Free v6.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_call_object_define_prop_4_2 v3 v6).val := assembled (k:="spec_call_object_define_prop_4") (xs:=[v3.val,v6.val]) r611 ⟨z3.1, z9, trivial⟩
    have h2 : Ready (.expr v0 v2 (F.spec_call_object_define_prop_4_2 v3 v6) v7) := ⟨⟨(first (inputs "ret" [v0.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_prop_3" [v3.val,v4.val,(@F.ret_2 .t_descriptor v0 v5).val] i3)))))), i2, (@total_spec_call_object_define_prop_4_2 v3 v6 (Witness.total v3 rfl) d1).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z13 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun v0 _v1 _v2 v3 v4 entry before _prior => by
    have i3 : (@F.spec_call_object_define_prop_4_2 v3 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] := projected (k:="spec_call_object_define_prop_4") (xs:=[v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val]) r611 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] := @expose_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (rest (inputs "spec_call_object_define_prop_4" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))) z3.2.1
    have z8 : Free (@F.value_object_1 v3).val := @make_value_object_1 v3 z3.1
    have z9 : Free (@F.resvalue_value_1 (@F.value_object_1 v3)).val := @make_resvalue_value_1 (@F.value_object_1 v3) z8
    have z10 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) z9
    have z11 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) z4.1 z10
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "out_ter" [v0.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (inputs "spec_call_object_define_prop_4" [v3.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, z11⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_define_props_0) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_define_props_0).val,v5.val,v6.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_define_props_0).val,v5.val,v6.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val := fromArgs v6 (@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] := @expose_sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value)) rfl (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))) z4
    have z6 : FreeList [v3.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v3 (@F.nil_0 .t_value) rfl (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1))))))) z5.2.1
    have z7 : Free (@F.spec_call_object_define_props_1_2 v2 v3).val := assembled (k:="spec_call_object_define_props_1") (xs:=[v2.val,v3.val]) r612 ⟨z5.1, z6.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_define_props_1_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_call_object_define_props_1_2 v2 v3 (first (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))) (first (inputs "::" [v3.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v2.val,(@F.sym47 .t_value v3 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v6.val,(@F.sym47 .t_value v2 (@F.sym47 .t_value v3 (@F.nil_0 .t_value))).val] (positive g1)))))))))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z10 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_1_2 (@F.value_object_1 v2) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_object_1 v2).val,v3.val] := projected (k:="spec_call_object_define_props_1") (xs:=[(@F.value_object_1 v2).val,v3.val]) r612 i3 before.2.2
    have z4 : Free (@F.spec_to_object_1 v3).val := assembled (k:="spec_to_object") (xs:=[v3.val]) r894 ⟨z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_object_1 v3) v5) := ⟨⟨i1, i2, (@total_spec_to_object_1 v3 (first (rest (inputs "spec_call_object_define_props_1" [(@F.value_object_1 v2).val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    have z8 : Free v2.val := bounded_object_loc v2 (Witness.total v2 rfl)
    have z9 : Free (@F.spec_call_object_define_props_2_2 v5 v2).val := assembled (k:="spec_call_object_define_props_2") (xs:=[v5.val,v2.val]) r613 ⟨z7, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_define_props_2_2 v5 v2) v4) := ⟨⟨i1, i2, (@total_spec_call_object_define_props_2_2 v5 v2 d1 (Witness.total v2 rfl)).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z12 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] := projected (k:="spec_call_object_define_props_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val]) r613 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (inputs "spec_call_object_define_props_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] i3)) z3.1
    have z7 : Free v4.val := bounded_object_loc v4 (Witness.total v4 rfl)
    have z8 : Free v5.val := bounded_strings v5 (first (rest (rest (inputs "object_properties_enumerable_keys_as_list" [v1.val,v4.val,v5.val] (positive g1)))))
    have z9 : Free (@F.nil_0 (.pair .t_string .t_descriptor)).val := @make_nil_0 (.pair .t_string .t_descriptor)
    have z10 : Free (@F.spec_call_object_define_props_3_4 v3 v4 v5 (@F.nil_0 (.pair .t_string .t_descriptor))).val := assembled (k:="spec_call_object_define_props_3") (xs:=[v3.val,v4.val,v5.val,(@F.nil_0 (.pair .t_string .t_descriptor)).val]) r614 ⟨z3.2.1, z7, z8, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_object_define_props_3_4 v3 v4 v5 (F.nil_0)) v6) := ⟨⟨(first (inputs "object_properties_enumerable_keys_as_list" [v1.val,v4.val,v5.val] (positive g1))), i2, (@total_spec_call_object_define_props_3_4 v3 v4 v5 (@F.nil_0 (.pair .t_string .t_descriptor)) (Witness.total v3 rfl) (Witness.total v4 rfl) (first (rest (rest (inputs "object_properties_enumerable_keys_as_list" [v1.val,v4.val,v5.val] (positive g1))))) (@total_nil_0 (.pair .t_string .t_descriptor)).2).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z13 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z13⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_3_4 v2 v3 (@F.nil_0 .t_string) v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.nil_0 .t_string).val,v4.val] := projected (k:="spec_call_object_define_props_3") (xs:=[v2.val,v3.val,(@F.nil_0 .t_string).val,v4.val]) r614 i3 before.2.2
    have z4 : Free (@F.spec_call_object_define_props_6_2 v2 v4).val := assembled (k:="spec_call_object_define_props_6") (xs:=[v2.val,v4.val]) r617 ⟨z3.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_call_object_define_props_6_2 v2 v4) v5) := ⟨⟨i1, i2, (@total_spec_call_object_define_props_6_2 v2 v4 (Witness.total v2 rfl) (first (rest (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.nil_0 .t_string).val,v4.val] i3)))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_3_4 v2 v3 (@F.sym47 .t_string v4 v5) v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] := projected (k:="spec_call_object_define_props_3") (xs:=[v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val]) r614 i3 before.2.2
    have z4 : FreeList [v4.val,v5.val] := @expose_sym47 .t_string v4 v5 rfl (first (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] i3)))) z3.2.2.1
    have z5 : Free (@F.spec_object_get_2 v3 v4).val := assembled (k:="spec_object_get") (xs:=[v3.val,v4.val]) r828 ⟨z3.2.1, z4.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_get_2 v3 v4) v8) := ⟨⟨i1, i2, (@total_spec_object_get_2 v3 v4 (Witness.total v3 rfl) (first (inputs "::" [v4.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] i3))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z8 : Free v8.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_call_object_define_props_4_6 v8 v2 v3 v4 v5 v6).val := assembled (k:="spec_call_object_define_props_4") (xs:=[v8.val,v2.val,v3.val,v4.val,v5.val,v6.val]) r615 ⟨z8, z3.1, z3.2.1, z4.1, z4.2.1, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_define_props_4_6 v8 v2 v3 v4 v5 v6) v7) := ⟨⟨i1, i2, (@total_spec_call_object_define_props_4_6 v8 v2 v3 v4 v5 v6 d1 (Witness.total v2 rfl) (Witness.total v3 rfl) (first (inputs "::" [v4.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] i3)))))) (first (rest (inputs "::" [v4.val,v5.val] (first (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] i3))))))) (first (rest (rest (rest (inputs "spec_call_object_define_props_3" [v2.val,v3.val,(@F.sym47 .t_string v4 v5).val,v6.val] i3)))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z12 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v8 v9 v10 v11 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_4_6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4 v5 v8 v9 v10).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] := projected (k:="spec_call_object_define_props_4") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val]) r615 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 v3).val] := @expose_res_normal_1 (@F.resvalue_value_1 v3) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3))))) z4.2.1
    have z6 : FreeList [v3.val] := @expose_resvalue_value_1 v3 (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3))))))) z5.1
    have z7 : Free (@F.spec_to_descriptor_1 v3).val := assembled (k:="spec_to_descriptor") (xs:=[v3.val]) r865 ⟨z6.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_descriptor_1 v3) v11) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3)))), i2, (@total_spec_to_descriptor_1 v3 (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3)))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v11.val.ok = true := (firstChild prior h1).1
    have z10 : Free v11.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_call_object_define_props_5_6 v4 v5 v8 v9 v10 v11).val := assembled (k:="spec_call_object_define_props_5") (xs:=[v4.val,v5.val,v8.val,v9.val,v10.val,v11.val]) r616 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z10, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_object_define_props_5_6 v4 v5 v8 v9 v10 v11) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3)))), i2, (@total_spec_call_object_define_props_5_6 v4 v5 v8 v9 v10 v11 (Witness.total v4 rfl) (Witness.total v5 rfl) (first (rest (rest (rest (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_call_object_define_props_4" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val,v5.val,v8.val,v9.val,v10.val] i3))))))) d1).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z14 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_5_6 v4 v5 v7 v8 v9 (@F.ret_2 .t_descriptor v0 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] := projected (k:="spec_call_object_define_props_5") (xs:=[v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val]) r616 i3 before.2.2
    have z4 : FreeList [v0.val,v3.val] := @expose_ret_2 .t_descriptor v0 v3 (first (rest (rest (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3))))))) z3.2.2.2.2.2.1
    have z5 : Free (@F.sym42 .t_string .t_descriptor v7 v3).val := assembled (k:=",") (xs:=[v7.val,v3.val]) r42 ⟨z3.2.2.1, z4.2.1, trivial⟩
    have z6 : Free (@F.sym38 (.pair .t_string .t_descriptor) v9 (@F.sym42 .t_string .t_descriptor v7 v3)).val := @make_sym38 (.pair .t_string .t_descriptor) v9 (@F.sym42 .t_string .t_descriptor v7 v3) z3.2.2.2.2.1 z5
    have z7 : Free (@F.spec_call_object_define_props_3_4 v4 v5 v8 (@F.sym38 (.pair .t_string .t_descriptor) v9 (@F.sym42 .t_string .t_descriptor v7 v3))).val := assembled (k:="spec_call_object_define_props_3") (xs:=[v4.val,v5.val,v8.val,(@F.sym38 (.pair .t_string .t_descriptor) v9 (@F.sym42 .t_string .t_descriptor v7 v3)).val]) r614 ⟨z3.1, z3.2.1, z3.2.2.2.1, z6, trivial⟩
    have h1 : Ready (.expr v0 v2 (F.spec_call_object_define_props_3_4 v4 v5 v8 (F.sym38 v9 (F.sym42 v7 v3))) v6) := ⟨⟨(first (inputs "ret" [v0.val,v3.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3))))))))), i2, (@total_spec_call_object_define_props_3_4 v4 v5 v8 (@F.sym38 (.pair .t_string .t_descriptor) v9 (@F.sym42 .t_string .t_descriptor v7 v3)) (Witness.total v4 rfl) (Witness.total v5 rfl) (first (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3))))) (@total_sym38 (.pair .t_string .t_descriptor) v9 (@F.sym42 .t_string .t_descriptor v7 v3) (first (rest (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3)))))) (@total_sym42 .t_string .t_descriptor v7 v3 (first (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3)))) (first (rest (inputs "ret" [v0.val,v3.val] (first (rest (rest (rest (rest (rest (inputs "spec_call_object_define_props_5" [v4.val,v5.val,v7.val,v8.val,v9.val,(@F.ret_2 .t_descriptor v0 v3).val] i3))))))))))).2).2).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z10 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z10⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_6_2 v2 (@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] := projected (k:="spec_call_object_define_props_6") (xs:=[v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val]) r617 i3 before.2.2
    have z4 : FreeList [(@F.sym42 .t_string .t_descriptor v3 v4).val,v5.val] := @expose_sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5 rfl (first (rest (inputs "spec_call_object_define_props_6" [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] i3))) z3.2.1
    have z5 : FreeList [v3.val,v4.val] := projected (k:=",") (xs:=[v3.val,v4.val]) r42 (first (inputs "::" [(@F.sym42 .t_string .t_descriptor v3 v4).val,v5.val] (first (rest (inputs "spec_call_object_define_props_6" [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] i3))))) z4.1
    have z6 : Free (@F.throw_true_0).val := bounded_bool (@F.throw_true_0) (@total_throw_true_0).2
    have z7 : Free (@F.spec_object_define_own_prop_4 v2 v3 v4 (@F.throw_true_0)).val := assembled (k:="spec_object_define_own_prop") (xs:=[v2.val,v3.val,v4.val,(@F.throw_true_0).val]) r788 ⟨z3.1, z5.1, z5.2.1, z6, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 v3 v4 (F.throw_true_0)) v6) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_4 v2 v3 v4 (@F.throw_true_0) (Witness.total v2 rfl) (first (inputs "," [v3.val,v4.val] (first (inputs "::" [(@F.sym42 .t_string .t_descriptor v3 v4).val,v5.val] (first (rest (inputs "spec_call_object_define_props_6" [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] i3))))))) (first (rest (inputs "," [v3.val,v4.val] (first (inputs "::" [(@F.sym42 .t_string .t_descriptor v3 v4).val,v5.val] (first (rest (inputs "spec_call_object_define_props_6" [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] i3)))))))) (@total_throw_true_0).2).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z10 : Free v6.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_call_object_define_props_7_3 v6 v2 v5).val := assembled (k:="spec_call_object_define_props_7") (xs:=[v6.val,v2.val,v5.val]) r618 ⟨z10, z3.1, z4.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_define_props_7_3 v6 v2 v5) v7) := ⟨⟨i1, i2, (@total_spec_call_object_define_props_7_3 v6 v2 v5 d1 (Witness.total v2 rfl) (first (rest (inputs "::" [(@F.sym42 .t_string .t_descriptor v3 v4).val,v5.val] (first (rest (inputs "spec_call_object_define_props_6" [v2.val,(@F.sym47 (.pair .t_string .t_descriptor) (@F.sym42 .t_string .t_descriptor v3 v4) v5).val] i3))))))).2⟩, ⟨before.1, before.2.1, z11⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z14 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_define_props_7_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val] := projected (k:="spec_call_object_define_props_7") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val]) r618 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (first (inputs "spec_call_object_define_props_7" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val] i3)) z3.1
    have z8 : Free (@F.spec_call_object_define_props_6_2 v3 v4).val := assembled (k:="spec_call_object_define_props_6") (xs:=[v3.val,v4.val]) r617 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_object_define_props_6_2 v3 v4) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (inputs "spec_call_object_define_props_7" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_call_object_define_props_6_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_call_object_define_props_7" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v3.val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z11 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z3 : FreeList [v2.val,(@F.nil_0 (.pair .t_string .t_descriptor)).val] := projected (k:="spec_call_object_define_props_6") (xs:=[v2.val,(@F.nil_0 (.pair .t_string .t_descriptor)).val]) r617 (@total_spec_call_object_define_props_6_2 v2 (@F.nil_0 (.pair .t_string .t_descriptor)) (Witness.total v2 rfl) (@total_nil_0 (.pair .t_string .t_descriptor)).2).2 before.2.2
    have z4 : Free (@F.value_object_1 v2).val := @make_value_object_1 v2 z3.1
    have z5 : Free (@F.resvalue_value_1 (@F.value_object_1 v2)).val := @make_resvalue_value_1 (@F.value_object_1 v2) z4
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) z5
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_seal_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_seal_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_seal_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_object_seal_1_1 v2).val := assembled (k:="spec_call_object_seal_1") (xs:=[v2.val]) r651 ⟨z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_seal_1_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_call_object_seal_1_1 v2 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z9 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free v2.val := bounded_object_loc v2 (Witness.total v2 rfl)
    have z5 : Free v3.val := bounded_strings v3 (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))
    have z6 : Free (@F.spec_call_object_seal_2_2 v2 v3).val := assembled (k:="spec_call_object_seal_2") (xs:=[v2.val,v3.val]) r652 ⟨z4, z5, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_seal_2_2 v2 v3) v4) := ⟨⟨(first (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1))), i2, (@total_spec_call_object_seal_2_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "object_properties_keys_as_list" [v0.val,v2.val,v3.val] (positive g1)))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_seal_2_2 v2 (@F.sym47 .t_string v4 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.sym47 .t_string v4 v3).val] := projected (k:="spec_call_object_seal_2") (xs:=[v2.val,(@F.sym47 .t_string v4 v3).val]) r652 i3 before.2.2
    have z4 : FreeList [v4.val,v3.val] := @expose_sym47 .t_string v4 v3 rfl (first (rest (inputs "spec_call_object_seal_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3))) z3.2.1
    have z5 : Free (@F.spec_object_get_own_prop_2 v2 v4).val := assembled (k:="spec_object_get_own_prop") (xs:=[v2.val,v4.val]) r832 ⟨z3.1, z4.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v4 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_seal_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_call_object_seal_3_4 v2 v4 v3 v6).val := assembled (k:="spec_call_object_seal_3") (xs:=[v2.val,v4.val,v3.val,v6.val]) r653 ⟨z3.1, z4.1, z4.2.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_seal_3_4 v2 v4 v3 v6) v5) := ⟨⟨i1, i2, (@total_spec_call_object_seal_3_4 v2 v4 v3 v6 (Witness.total v2 rfl) (first (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_seal_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3))))) (first (rest (inputs "::" [v4.val,v3.val] (first (rest (inputs "spec_call_object_seal_2" [v2.val,(@F.sym47 .t_string v4 v3).val] i3)))))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_seal_3_4 v3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v6))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] := projected (k:="spec_call_object_seal_3") (xs:=[v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val]) r653 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 v6).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 v6) (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))) z3.2.2.2.1
    have z5 : FreeList [v6.val] := @expose_full_descriptor_some_1 v6 (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3)))))))) z4.2.1
    have z6 : Free (@F.attributes_with_configurable_2 v6 (@F.false_0)).val := @make_attributes_with_configurable_2 v6 (@F.false_0) (by obtain ⟨w_0_0, w_0_1⟩ := shapeAttr v6 (Stored.attrFits v6 (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))))))); exact (@total_attributes_with_configurable_2 v6 (@F.false_0) (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3)))))))))) (@total_false_0).2 w_0_0 w_0_1).2) z5.1
    have z7 : Free (choose (holds (F.attributes_configurable_1 v6)) (F.attributes_with_configurable_2 v6 (F.false_0)) v6).val := eitherFree (holds (F.attributes_configurable_1 v6)) (@F.attributes_with_configurable_2 v6 (@F.false_0)) v6 z6 z5.1
    have z8 : Free v7.val := moved g1 z7
    have z9 : Free (@F.descriptor_of_attributes_1 v7).val := @make_descriptor_of_attributes_1 v7 (SiteModel.Rep.clean (description v7 (Stored.attrFits v7 (transfer g1 (alternatives (holds (F.attributes_configurable_1 v6)) (@F.attributes_with_configurable_2 v6 (@F.false_0)) v6 (by obtain ⟨w_0_0, w_0_1⟩ := shapeAttr v6 (Stored.attrFits v6 (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))))))); exact (@total_attributes_with_configurable_2 v6 (@F.false_0) (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3)))))))))) (@total_false_0).2 w_0_0 w_0_1).2) (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))))))))))) z8
    have z10 : Free (@F.throw_true_0).val := bounded_bool (@F.throw_true_0) (@total_throw_true_0).2
    have z11 : Free (@F.spec_object_define_own_prop_4 v3 v5 (@F.descriptor_of_attributes_1 v7) (@F.throw_true_0)).val := assembled (k:="spec_object_define_own_prop") (xs:=[v3.val,v5.val,(@F.descriptor_of_attributes_1 v7).val,(@F.throw_true_0).val]) r788 ⟨z3.1, z3.2.1, z9, z10, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 v5 (F.descriptor_of_attributes_1 v7) (F.throw_true_0)) v8) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))), i2, (@total_spec_object_define_own_prop_4 v3 v5 (@F.descriptor_of_attributes_1 v7) (@F.throw_true_0) (Witness.total v3 rfl) (first (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))) (SiteModel.Rep.clean (description v7 (Stored.attrFits v7 (transfer g1 (alternatives (holds (F.attributes_configurable_1 v6)) (@F.attributes_with_configurable_2 v6 (@F.false_0)) v6 (by obtain ⟨w_0_0, w_0_1⟩ := shapeAttr v6 (Stored.attrFits v6 (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))))))); exact (@total_attributes_with_configurable_2 v6 (@F.false_0) (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3)))))))))) (@total_false_0).2 w_0_0 w_0_1).2) (first (inputs "full_descriptor_some" [v6.val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))))))))))) (@total_throw_true_0).2).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z14 : Free v8.val := (firstChild prior h2).2
    have z15 : Free (@F.spec_call_object_seal_4_3 v3 v4 v8).val := assembled (k:="spec_call_object_seal_4") (xs:=[v3.val,v4.val,v8.val]) r654 ⟨z3.1, z3.2.2.1, z14, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_call_object_seal_4_3 v3 v4 v8) v9) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3))))))), i2, (@total_spec_call_object_seal_4_3 v3 v4 v8 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_call_object_seal_3" [v3.val,v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v6)).val] i3)))) d2).2⟩, ⟨z4.1, before.2.1, z15⟩⟩
    have d3 : v9.val.ok = true := (later prior h3).1
    have z18 : Free v9.val := (later prior h3).2
    exact ⟨⟨d3, z18⟩, twoMore h2 h3⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
