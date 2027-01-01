import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily10 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family10 cfg g xs) : Transfer g xs :=
  Execution.Family10.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_equal_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.binary_op_equal_0).val,v2.val,v3.val] := projected (k:="expr_binary_op_3") (xs:=[(@F.binary_op_equal_0).val,v2.val,v3.val]) r225 i3 before.2.2
    have z4 : Free (@F.spec_equal_2 v2 v3).val := assembled (k:="spec_equal") (xs:=[v2.val,v3.val]) r713 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_equal_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_equal_2 v2 v3 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_equal_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_equal_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_disequal_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.binary_op_disequal_0).val,v2.val,v3.val] := projected (k:="expr_binary_op_3") (xs:=[(@F.binary_op_disequal_0).val,v2.val,v3.val]) r225 i3 before.2.2
    have z4 : Free (@F.spec_equal_2 v2 v3).val := assembled (k:="spec_equal") (xs:=[v2.val,v3.val]) r713 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_equal_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_equal_2 v2 v3 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_disequal_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_disequal_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.expr_binary_op_disequal_1_1 v4).val := assembled (k:="expr_binary_op_disequal_1") (xs:=[v4.val]) r228 ⟨z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_binary_op_disequal_1_1 v4) v5) := ⟨⟨i1, i2, (@total_expr_binary_op_disequal_1_1 v4 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.expr_binary_op_disequal_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] := projected (k:="expr_binary_op_disequal_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val]) r228 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) (first (inputs "expr_binary_op_disequal_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)) z3.1
    have z8 : Free (@F.prim_bool_1 (@F.negb_1 v3)).val := bounded_prim (@F.prim_bool_1 (@F.negb_1 v3)) (@total_prim_bool_1 (@F.negb_1 v3) (@total_negb_1 v3 (first (inputs "prim_bool" [v3.val] (first (inputs "value_prim" [(@F.prim_bool_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] (first (inputs "expr_binary_op_disequal_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)))))))))))))).2).2
    have z9 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)) z8
    have z10 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))) z9
    have z11 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))) z10
    have z12 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) z4.1 z11
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] (first (inputs "expr_binary_op_disequal_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))) (@total_value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3)) (@total_prim_bool_1 (@F.negb_1 v3) (@total_negb_1 v3 (first (inputs "prim_bool" [v3.val] (first (inputs "value_prim" [(@F.prim_bool_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val] (first (inputs "expr_binary_op_disequal_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)))))))))))))).2).2).2).2).2).2, z12⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 g2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_equal_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_equal") (xs:=[v2.val,v3.val]) r713 i3 before.2.2
    have z4 : Free (@F.type_of_1 v2).val := @make_type_of_1 v2
    have z5 : Free v4.val := moved g1 z4
    have z6 : Free (@F.type_of_1 v3).val := @make_type_of_1 v3
    have z7 : Free v5.val := moved g2 z6
    have z8 : Free (@F.spec_equal_1_4 v4 v5 v2 v3).val := assembled (k:="spec_equal_1") (xs:=[v4.val,v5.val,v2.val,v3.val]) r714 ⟨z5, z7, z3.1, z3.2.1, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_equal_1_4 v4 v5 v2 v3) v6) := ⟨⟨i1, i2, (@total_spec_equal_1_4 v4 v5 v2 v3 (transfer g1 (@total_type_of_1 v2 (first (inputs "spec_equal" [v2.val,v3.val] i3))).2) (transfer g2 (@total_type_of_1 v3 (first (rest (inputs "spec_equal" [v2.val,v3.val] i3)))).2) (first (inputs "spec_equal" [v2.val,v3.val] i3)) (first (rest (inputs "spec_equal" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d3 : v6.val.ok = true := (firstChild prior h3).1
    have z11 : Free v6.val := (firstChild prior h3).2
    exact ⟨⟨d3, z11⟩, oneMore h3⟩)
  (fun v0 _v1 v2 v3 v4 v5 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_equal_1_4 v4 v4 v2 v3).val.ok = true := entry.2.2
    have z6 : Free (@F.prim_bool_1 v5).val := bounded_prim (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 (transfer g1 (@total_equality_test_for_same_type_3 v4 v2 v3 (first (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] i3)) (first (rest (rest (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] i3)))) (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] i3)))))).2)).2
    have z7 : Free (@F.value_prim_1 (@F.prim_bool_1 v5)).val := @make_value_prim_1 (@F.prim_bool_1 v5) z6
    have z8 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) z7
    have z9 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) z8
    have z10 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) before.1 z9
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) (@total_value_prim_1 (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 (transfer g1 (@total_equality_test_for_same_type_3 v4 v2 v3 (first (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] i3)) (first (rest (rest (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] i3)))) (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v4.val,v2.val,v3.val] i3)))))).2)).2).2).2).2).2, z10⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _gextra1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_equal_1_4 v4 v5 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v2.val,v3.val] := projected (k:="spec_equal_1") (xs:=[v4.val,v5.val,v2.val,v3.val]) r714 i3 before.2.2
    have z4 : Free (@F.true_0).val := bounded_bool (@F.true_0) (@total_true_0).2
    have z5 : Free (@F.spec_equal_2_1 (@F.true_0)).val := assembled (k:="spec_equal_2") (xs:=[(@F.true_0).val]) r715 ⟨z4, trivial⟩
    have z6 : Free (@F.spec_to_number_0).val := assembled (k:="spec_to_number") (xs:=[]) r890 trivial
    have z7 : Free (@F.spec_equal_3_3 v2 (@F.spec_to_number_0) v3).val := assembled (k:="spec_equal_3") (xs:=[v2.val,(@F.spec_to_number_0).val,v3.val]) r716 ⟨z3.2.2.1, z6, z3.2.2.2.1, trivial⟩
    have z8 : Free (@F.spec_equal_3_3 v3 (@F.spec_to_number_0) v2).val := assembled (k:="spec_equal_3") (xs:=[v3.val,(@F.spec_to_number_0).val,v2.val]) r716 ⟨z3.2.2.2.1, z6, z3.2.2.1, trivial⟩
    have z9 : Free (@F.spec_to_primitive_auto_0).val := assembled (k:="spec_to_primitive_auto") (xs:=[]) r896 trivial
    have z10 : Free (@F.spec_equal_3_3 v2 (@F.spec_to_primitive_auto_0) v3).val := assembled (k:="spec_equal_3") (xs:=[v2.val,(@F.spec_to_primitive_auto_0).val,v3.val]) r716 ⟨z3.2.2.1, z9, z3.2.2.2.1, trivial⟩
    have z11 : Free (@F.spec_equal_3_3 v3 (@F.spec_to_primitive_auto_0) v2).val := assembled (k:="spec_equal_3") (xs:=[v3.val,(@F.spec_to_primitive_auto_0).val,v2.val]) r716 ⟨z3.2.2.2.1, z9, z3.2.2.1, trivial⟩
    have z12 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z13 : Free (@F.spec_equal_2_1 (@F.false_0)).val := assembled (k:="spec_equal_2") (xs:=[(@F.false_0).val]) r715 ⟨z12, trivial⟩
    have z14 : Free (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))).val := eitherFree ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (@F.spec_equal_3_3 v3 (@F.spec_to_primitive_auto_0) v2) (@F.spec_equal_2_1 (@F.false_0)) z11 z13
    have z15 : Free (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))).val := eitherFree (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (@F.spec_equal_3_3 v2 (@F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))) z10 z14
    have z16 : Free (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))).val := eitherFree (v5 = (F.type_bool_0)) (@F.spec_equal_3_3 v2 (@F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))) z7 z15
    have z17 : Free (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))).val := eitherFree (v4 = (F.type_bool_0)) (@F.spec_equal_3_3 v3 (@F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))) z8 z16
    have z18 : Free (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))))).val := eitherFree ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (@F.spec_equal_3_3 v3 (@F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))) z8 z17
    have z19 : Free (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))))).val := eitherFree ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (@F.spec_equal_3_3 v2 (@F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))))) z7 z18
    have z20 : Free (choose ((v4 = (F.type_undef_0)) ∧ (v5 = (F.type_null_0))) (F.spec_equal_2_1 (F.true_0)) (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))))))).val := eitherFree ((v4 = (F.type_undef_0)) ∧ (v5 = (F.type_null_0))) (@F.spec_equal_2_1 (@F.true_0)) (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))))) z5 z19
    have z21 : Free (choose ((v4 = (F.type_null_0)) ∧ (v5 = (F.type_undef_0))) (F.spec_equal_2_1 (F.true_0)) (choose ((v4 = (F.type_undef_0)) ∧ (v5 = (F.type_null_0))) (F.spec_equal_2_1 (F.true_0)) (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))))))).val := eitherFree ((v4 = (F.type_null_0)) ∧ (v5 = (F.type_undef_0))) (@F.spec_equal_2_1 (@F.true_0)) (choose ((v4 = (F.type_undef_0)) ∧ (v5 = (F.type_null_0))) (F.spec_equal_2_1 (F.true_0)) (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))))))) z5 z20
    have z22 : Free v6.val := moved g1 z21
    have h2 : Ready (.expr v0 v1 v6 v7) := ⟨⟨i1, i2, (transfer g1 (alternatives ((v4 = (F.type_null_0)) ∧ (v5 = (F.type_undef_0))) (@F.spec_equal_2_1 (@F.true_0)) (choose ((v4 = (F.type_undef_0)) ∧ (v5 = (F.type_null_0))) (F.spec_equal_2_1 (F.true_0)) (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))))))) (@total_spec_equal_2_1 (@F.true_0) (@total_true_0).2).2 (alternatives ((v4 = (F.type_undef_0)) ∧ (v5 = (F.type_null_0))) (@F.spec_equal_2_1 (@F.true_0)) (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))))) (@total_spec_equal_2_1 (@F.true_0) (@total_true_0).2).2 (alternatives ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (@F.spec_equal_3_3 v2 (@F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))))) (@total_spec_equal_3_3 v2 (@F.spec_to_number_0) v3 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))) (@total_spec_to_number_0).2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))))).2 (alternatives ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (@F.spec_equal_3_3 v3 (@F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))) (@total_spec_equal_3_3 v3 (@F.spec_to_number_0) v2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))) (@total_spec_to_number_0).2 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))).2 (alternatives (v4 = (F.type_bool_0)) (@F.spec_equal_3_3 v3 (@F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))) (@total_spec_equal_3_3 v3 (@F.spec_to_number_0) v2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))) (@total_spec_to_number_0).2 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))).2 (alternatives (v5 = (F.type_bool_0)) (@F.spec_equal_3_3 v2 (@F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))) (@total_spec_equal_3_3 v2 (@F.spec_to_number_0) v3 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))) (@total_spec_to_number_0).2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))))).2 (alternatives (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (@F.spec_equal_3_3 v2 (@F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))) (@total_spec_equal_3_3 v2 (@F.spec_to_primitive_auto_0) v3 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))) (@total_spec_to_primitive_auto_0).2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3)))))).2 (alternatives ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (@F.spec_equal_3_3 v3 (@F.spec_to_primitive_auto_0) v2) (@F.spec_equal_2_1 (@F.false_0)) (@total_spec_equal_3_3 v3 (@F.spec_to_primitive_auto_0) v2 (first (rest (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))) (@total_spec_to_primitive_auto_0).2 (first (rest (rest (inputs "spec_equal_1" [v4.val,v5.val,v2.val,v3.val] i3))))).2 (@total_spec_equal_2_1 (@F.false_0) (@total_false_0).2).2)))))))))⟩, ⟨before.1, before.2.1, z22⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z25 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z25⟩, oneMore h2⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_equal_2_1 v2).val.ok = true := entry.2.2
    have z4 : Free (@F.prim_bool_1 v2).val := bounded_prim (@F.prim_bool_1 v2) (@total_prim_bool_1 v2 (first (inputs "spec_equal_2" [v2.val] i3))).2
    have z5 : Free (@F.value_prim_1 (@F.prim_bool_1 v2)).val := @make_value_prim_1 (@F.prim_bool_1 v2) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_value_prim_1 (@F.prim_bool_1 v2) (@total_prim_bool_1 v2 (first (inputs "spec_equal_2" [v2.val] i3))).2).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_equal_3_3 v2 v4 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v4.val,v3.val] := projected (k:="spec_equal_3") (xs:=[v2.val,v4.val,v3.val]) r716 i3 before.2.2
    have z4 : Free (@F.alt0 v4 v3).val := @make_alt0 v4 v3 (convertRequest v4 v3 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_equal_3" [v2.val,v4.val,v3.val] i3))))).2 z3.2.2.1
    have h1 : Ready (.expr v0 v1 (F.alt0 v4 v3) v5) := ⟨⟨i1, i2, (convertRequest v4 v3 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_equal_3" [v2.val,v4.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_equal_4_2 v2 v5).val := assembled (k:="spec_equal_4") (xs:=[v2.val,v5.val]) r717 ⟨z3.1, z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_equal_4_2 v2 v5) v6) := ⟨⟨i1, i2, (@total_spec_equal_4_2 v2 v5 (first (inputs "spec_equal_3" [v2.val,v4.val,v3.val] i3)) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z11 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_equal_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] := projected (k:="spec_equal_4") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r717 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v4).val] := @expose_res_normal_1 (@F.resvalue_value_1 v4) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))) z4.2.1
    have z6 : FreeList [v4.val] := @expose_resvalue_value_1 v4 (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))))) z5.1
    have z7 : Free (@F.spec_equal_2 v3 v4).val := assembled (k:="spec_equal") (xs:=[v3.val,v4.val]) r713 ⟨z3.1, z6.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_equal_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_equal_2 v3 v4 (first (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z10 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z10⟩, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_strict_equal_0) v2 v3).val.ok = true := entry.2.2
    have z6 : Free (@F.prim_bool_1 v4).val := bounded_prim (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (@total_strict_equality_test_2 v2 v3 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_equal_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_equal_0).val,v2.val,v3.val] i3))))).2)).2
    have z7 : Free (@F.value_prim_1 (@F.prim_bool_1 v4)).val := @make_value_prim_1 (@F.prim_bool_1 v4) z6
    have z8 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) z7
    have z9 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) z8
    have z10 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) before.1 z9
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (@total_strict_equality_test_2 v2 v3 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_equal_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_equal_0).val,v2.val,v3.val] i3))))).2)).2).2).2).2).2, z10⟩, noMore⟩)
  (fun v0 _v1 v2 v3 v4 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_strict_disequal_0) v2 v3).val.ok = true := entry.2.2
    have z6 : Free (@F.prim_bool_1 v4).val := bounded_prim (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (@total_negb_1 (@F.strict_equality_test_2 v2 v3) (@total_strict_equality_test_2 v2 v3 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_disequal_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_disequal_0).val,v2.val,v3.val] i3))))).2).2)).2
    have z7 : Free (@F.value_prim_1 (@F.prim_bool_1 v4)).val := @make_value_prim_1 (@F.prim_bool_1 v4) z6
    have z8 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) z7
    have z9 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) z8
    have z10 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) before.1 z9
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (@total_negb_1 (@F.strict_equality_test_2 v2 v3) (@total_strict_equality_test_2 v2 v3 (first (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_disequal_0).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_strict_disequal_0).val,v2.val,v3.val] i3))))).2).2)).2).2).2).2).2, z10⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.expr_binary_op_3_3 v2 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v4.val,v5.val] := projected (k:="expr_binary_op_3") (xs:=[v2.val,v4.val,v5.val]) r225 i3 before.2.2
    have z4 : Free (@F.spec_to_int32_1 v4).val := assembled (k:="spec_to_int32") (xs:=[v4.val]) r886 ⟨z3.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_int32_1 v4) v6) := ⟨⟨i1, i2, (@total_spec_to_int32_1 v4 (first (rest (inputs "expr_binary_op_3" [v2.val,v4.val,v5.val] i3)))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z7 : Free v6.val := (firstChild prior h2).2
    have z8 : Free v3.val := bounded_bits v3 (Witness.total v3 rfl)
    have z9 : Free (@F.expr_bitwise_op_1_3 v3 v6 v5).val := assembled (k:="expr_bitwise_op_1") (xs:=[v3.val,v6.val,v5.val]) r230 ⟨z8, z7, z3.2.2.1, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.expr_bitwise_op_1_3 v3 v6 v5) v7) := ⟨⟨i1, i2, (@total_expr_bitwise_op_1_3 v3 v6 v5 (Witness.total v3 rfl) d2 (first (rest (rest (inputs "expr_binary_op_3" [v2.val,v4.val,v5.val] i3))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d3 : v7.val.ok = true := (later prior h3).1
    have z12 : Free v7.val := (later prior h3).2
    exact ⟨⟨d3, z12⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_bitwise_op_1_3 v3 (@F.ret_2 .t_int v1 v4) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] := projected (k:="expr_bitwise_op_1") (xs:=[v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val]) r230 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_int v1 v4 (first (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))) z3.2.1
    have z5 : Free (@F.spec_to_int32_1 v5).val := assembled (k:="spec_to_int32") (xs:=[v5.val]) r886 ⟨z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_int32_1 v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))))), i2, (@total_spec_to_int32_1 v5 (first (rest (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_bitwise_op_2_3 v3 v4 v6).val := assembled (k:="expr_bitwise_op_2") (xs:=[v3.val,v4.val,v6.val]) r231 ⟨z3.1, z4.2.1, z8, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_bitwise_op_2_3 v3 v4 v6) v7) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))))), i2, (@total_expr_bitwise_op_2_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3)))))) d1).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z12 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 g1 entry before _prior => by
    have i3 : (@F.expr_bitwise_op_2_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] := projected (k:="expr_bitwise_op_2") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val]) r231 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_int v1 v5 (first (rest (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))) z3.2.2.1
    have z7 : Free (@F.prim_number_1 v6).val := bounded_prim (@F.prim_number_1 v6) (SiteModel.Rep.clean (primNumber v6 (transferRep g1 (numberOfInt (@F.alt2 v3 v4 v5) (Stored.integerFits (@F.alt2 v3 v4 v5) (integerBinary v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))))).2)))))
    have z8 : Free (@F.value_prim_1 (@F.prim_number_1 v6)).val := @make_value_prim_1 (@F.prim_number_1 v6) z7
    have z9 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)) z8
    have z10 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))) z9
    have z11 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) z4.1 z10
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) (first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)) (SiteModel.Rep.clean (primValue (@F.prim_number_1 v6) (primNumber v6 (transferRep g1 (numberOfInt (@F.alt2 v3 v4 v5) (Stored.integerFits (@F.alt2 v3 v4 v5) (integerBinary v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))))).2))))))).2).2).2, z11⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_binary_op_3 v4 v2 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v2.val,v5.val] := projected (k:="expr_binary_op") (xs:=[v4.val,v2.val,v5.val]) r222 i3 before.2.2
    have z4 : Free (@F.spec_expr_get_value_1 v4).val := assembled (k:="spec_expr_get_value") (xs:=[v4.val]) r724 ⟨z3.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_expr_get_value_1 v4) v6) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1 v4 (first (inputs "expr_binary_op" [v4.val,v2.val,v5.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z7 : Free v6.val := (firstChild prior h2).2
    have z8 : Free v3.val := bounded_bool v3 (first (rest (inputs "lazy_op" [v2.val,v3.val] (positive g1))))
    have z9 : Free (@F.expr_lazy_op_1_3 v3 v6 v5).val := assembled (k:="expr_lazy_op_1") (xs:=[v3.val,v6.val,v5.val]) r253 ⟨z8, z7, z3.2.2.1, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.expr_lazy_op_1_3 v3 v6 v5) v7) := ⟨⟨i1, i2, (@total_expr_lazy_op_1_3 v3 v6 v5 (first (rest (inputs "lazy_op" [v2.val,v3.val] (positive g1)))) d2 (first (rest (rest (inputs "expr_binary_op" [v4.val,v2.val,v5.val] i3))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d3 : v7.val.ok = true := (later prior h3).1
    have z12 : Free v7.val := (later prior h3).2
    exact ⟨⟨d3, z12⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_lazy_op_1_3 v3 (@F.ret_2 .t_value v1 v5) v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] := projected (k:="expr_lazy_op_1") (xs:=[v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val]) r253 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_value v1 v5 (first (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3))) z3.2.1
    have z5 : Free (@F.spec_to_boolean_1 v5).val := assembled (k:="spec_to_boolean") (xs:=[v5.val]) r864 ⟨z4.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_to_boolean_1 v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3))))), i2, (@total_spec_to_boolean_1 v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3))))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_lazy_op_2_4 v3 v5 v6 v4).val := assembled (k:="expr_lazy_op_2") (xs:=[v3.val,v5.val,v6.val,v4.val]) r254 ⟨z3.1, z4.2.1, z8, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_lazy_op_2_4 v3 v5 v6 v4) v7) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3))))), i2, (@total_expr_lazy_op_2_4 v3 v5 v6 v4 (first (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3)) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3)))))) d1 (first (rest (rest (inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z12 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 _g1 entry before _prior => by
    have i3 : (@F.expr_lazy_op_2_4 v3 v6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))) v5).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] := projected (k:="expr_lazy_op_2") (xs:=[v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val]) r254 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (rest (rest (inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] i3)))) z3.2.2.1
    have z9 : Free (@F.resvalue_value_1 v6).val := @make_resvalue_value_1 v6 z3.2.1
    have z10 : Free (@F.res_normal_1 (@F.resvalue_value_1 v6)).val := @make_res_normal_1 (@F.resvalue_value_1 v6) z9
    have z11 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) z4.1 z10
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (rest (inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 v6) (@total_resvalue_value_1 v6 (first (rest (inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] i3)))).2).2).2, z11⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_lazy_op_2_4 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v6).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] := projected (k:="expr_lazy_op_2") (xs:=[v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val]) r254 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (first (rest (rest (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] i3)))) z3.2.2.1
    have z8 : Free (@F.spec_expr_get_value_1 v6).val := assembled (k:="spec_expr_get_value") (xs:=[v6.val]) r724 ⟨z3.2.2.2.1, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] i3)))))), i2, (@total_spec_expr_get_value_1 v6 (first (rest (rest (rest (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] i3)))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z11 : Free v7.val := (firstChild prior h2).2
    have z12 : Free (@F.expr_lazy_op_2_1_1 v7).val := assembled (k:="expr_lazy_op_2_1") (xs:=[v7.val]) r255 ⟨z11, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.expr_lazy_op_2_1_1 v7) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val] (first (rest (rest (inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] i3)))))), i2, (@total_expr_lazy_op_2_1_1 v7 d2).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d3 : v8.val.ok = true := (later prior h3).1
    have z15 : Free v8.val := (later prior h3).2
    exact ⟨⟨d3, z15⟩, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.expr_lazy_op_2_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v1 v3).val] := projected (k:="expr_lazy_op_2_1") (xs:=[(@F.ret_2 .t_value v1 v3).val]) r255 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_ret_2 .t_value v1 v3 (first (inputs "expr_lazy_op_2_1" [(@F.ret_2 .t_value v1 v3).val] i3)) z3.1
    have z5 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z4.2.1
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 v3)).val := @make_res_normal_1 (@F.resvalue_value_1 v3) z5
    have z7 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_lazy_op_2_1" [(@F.ret_2 .t_value v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_lazy_op_2_1" [(@F.ret_2 .t_value v1 v3).val] i3)))))).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_conditional_3 v2 v3 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="expr_conditional") (xs:=[v2.val,v3.val,v4.val]) r238 i3 before.2.2
    have z4 : Free (@F.spec_to_boolean_0).val := assembled (k:="spec_to_boolean") (xs:=[]) r863 trivial
    have z5 : Free (@F.spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v2).val := assembled (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_boolean_0).val,v2.val]) r726 ⟨z4, z3.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5) := ⟨⟨i1, i2, (@total_spec_expr_get_value_conv_2 (@F.spec_to_boolean_0) v2 (@total_spec_to_boolean_0).2 (first (inputs "expr_conditional" [v2.val,v3.val,v4.val] i3))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.expr_conditional_1_3 v5 v3 v4).val := assembled (k:="expr_conditional_1") (xs:=[v5.val,v3.val,v4.val]) r239 ⟨z8, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_conditional_1_3 v5 v3 v4) v6) := ⟨⟨i1, i2, (@total_expr_conditional_1_3 v5 v3 v4 d1 (first (rest (inputs "expr_conditional" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "expr_conditional" [v2.val,v3.val,v4.val] i3))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_conditional_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))) v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] := projected (k:="expr_conditional_1") (xs:=[(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val]) r239 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.value_prim_1 (@F.prim_bool_1 v4)).val] := @expose_vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (first (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] i3)) z3.1
    have z6 : Free (choose (v4 = (F.true_0)) v5 v6).val := eitherFree (v4 = (F.true_0)) v5 v6 z3.2.1 z3.2.2.1
    have z7 : Free v3.val := moved g1 z6
    have z8 : Free (@F.spec_expr_get_value_1 v3).val := assembled (k:="spec_expr_get_value") (xs:=[v3.val]) r724 ⟨z7, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_expr_get_value_1 v3) v7) := ⟨⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 v4)).val] (first (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] i3)))), i2, (@total_spec_expr_get_value_1 v3 (transfer g1 (alternatives (v4 = (F.true_0)) v5 v6 (first (rest (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] i3))) (first (rest (rest (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] i3))))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z11 : Free v7.val := (firstChild prior h2).2
    have z12 : Free (@F.expr_conditional_2_1 v7).val := assembled (k:="expr_conditional_2") (xs:=[v7.val]) r240 ⟨z11, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.expr_conditional_2_1 v7) v8) := ⟨⟨(first (inputs "vret" [v1.val,(@F.value_prim_1 (@F.prim_bool_1 v4)).val] (first (inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] i3)))), i2, (@total_expr_conditional_2_1 v7 d2).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d3 : v8.val.ok = true := (later prior h3).1
    have z15 : Free v8.val := (later prior h3).2
    exact ⟨⟨d3, z15⟩, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.expr_conditional_2_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_value v1 v3).val] := projected (k:="expr_conditional_2") (xs:=[(@F.ret_2 .t_value v1 v3).val]) r240 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_ret_2 .t_value v1 v3 (first (inputs "expr_conditional_2" [(@F.ret_2 .t_value v1 v3).val] i3)) z3.1
    have z5 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z4.2.1
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 v3)).val := @make_res_normal_1 (@F.resvalue_value_1 v3) z5
    have z7 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) z4.1 z6
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "ret" [v1.val,v3.val] (first (inputs "expr_conditional_2" [(@F.ret_2 .t_value v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (inputs "ret" [v1.val,v3.val] (first (inputs "expr_conditional_2" [(@F.ret_2 .t_value v1 v3).val] i3)))))).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (show E .t_ext_expr from (@F.expr_assign_3 v3 v2 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v2.val,v4.val] := projected (k:="expr_assign") (xs:=[v3.val,v2.val,v4.val]) r215 i3 before.2.2
    have h1 : Ready (.expr v0 v1 v3 v6) := ⟨⟨i1, i2, (first (inputs "expr_assign" [v3.val,v2.val,v4.val] i3))⟩, ⟨before.1, before.2.1, z3.1⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z6 : Free v6.val := (firstChild prior h1).2
    have z7 : Free (@F.expr_assign_1_3 v6 v2 v4).val := assembled (k:="expr_assign_1") (xs:=[v6.val,v2.val,v4.val]) r216 ⟨z6, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.expr_assign_1_3 v6 v2 v4) v5) := ⟨⟨i1, i2, (@total_expr_assign_1_3 v6 v2 v4 d1 (Witness.total v2 rfl) (first (rest (rest (inputs "expr_assign" [v3.val,v2.val,v4.val] i3))))).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z10 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z10⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.None_0 .t_binary_op) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] := projected (k:="expr_assign_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val]) r216 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v3).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v3) (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] i3)) z3.1
    have z6 : Free (@F.spec_expr_get_value_1 v4).val := assembled (k:="spec_expr_get_value") (xs:=[v4.val]) r724 ⟨z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] i3)))), i2, (@total_spec_expr_get_value_1 v4 (first (rest (rest (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_assign_4_2 (@F.res_normal_1 v3) v5).val := assembled (k:="expr_assign_4") (xs:=[(@F.res_normal_1 v3).val,v5.val]) r220 ⟨z4.2.1, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_assign_4_2 v3 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] i3)))), i2, (@total_expr_assign_4_2 (@F.res_normal_1 v3) v5 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] i3))))) d1).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z13 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  step

theorem transferFamily11 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family11 cfg g xs) : Transfer g xs :=
  Execution.Family11.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.Some_1 .t_binary_op v4) v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] := projected (k:="expr_assign_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val]) r216 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v3).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v3) (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3)) z3.1
    have z5 : FreeList [v3.val] := @expose_res_normal_1 v3 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3))))) z4.2.1
    have z6 : FreeList [v4.val] := projected (k:="Some") (xs:=[v4.val]) r70 (@total_Some_1 .t_binary_op v4 (Witness.total v4 rfl)).2 z3.2.1
    have z7 : Free (@F.spec_get_value_1 v3).val := assembled (k:="spec_get_value") (xs:=[v3.val]) r762 ⟨z5.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_get_value_1 v3) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3)))), i2, (@total_spec_get_value_1 v3 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z10 : Free v6.val := (firstChild prior h1).2
    have z11 : Free (@F.expr_assign_2_4 (@F.res_normal_1 v3) v6 v4 v5).val := assembled (k:="expr_assign_2") (xs:=[(@F.res_normal_1 v3).val,v6.val,v4.val,v5.val]) r217 ⟨z4.2.1, z10, z6.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_assign_2_4 v3 v6 v4 v5) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3)))), i2, (@total_expr_assign_2_4 (@F.res_normal_1 v3) v6 v4 v5 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3))))) d1 (Witness.total v4 rfl) (first (rest (rest (inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3))))).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z14 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_2_4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5) v4 v6).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] := projected (k:="expr_assign_2") (xs:=[(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val]) r217 i3 before.2.2
    have z5 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_value v1 v5 (first (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3))) z3.2.1
    have z6 : Free (@F.spec_expr_get_value_1 v6).val := assembled (k:="spec_expr_get_value") (xs:=[v6.val]) r724 ⟨z3.2.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3))))), i2, (@total_spec_expr_get_value_1 v6 (first (rest (rest (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3)))))).2⟩, ⟨z5.1, before.2.1, z6⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z9 : Free v7.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_assign_3_4 (@F.res_normal_1 v3) v5 v4 v7).val := assembled (k:="expr_assign_3") (xs:=[(@F.res_normal_1 v3).val,v5.val,v4.val,v7.val]) r218 ⟨z3.1, z5.2.1, z3.2.2.1, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_assign_3_4 v3 v5 v4 v7) v8) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3))))), i2, (@total_expr_assign_3_4 (@F.res_normal_1 v3) v5 v4 v7 (first (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3)) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3)))))) (Witness.total v4 rfl) d1).2⟩, ⟨z5.1, before.2.1, z10⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z13 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_3_4 (@F.res_normal_1 v3) v5 v4 (@F.ret_2 .t_value v1 v6)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] := projected (k:="expr_assign_3") (xs:=[(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val]) r218 i3 before.2.2
    have z5 : FreeList [v1.val,v6.val] := @expose_ret_2 .t_value v1 v6 (first (rest (rest (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3))))) z3.2.2.2.1
    have z6 : Free (@F.expr_binary_op_3_3 v4 v5 v6).val := assembled (k:="expr_binary_op_3") (xs:=[v4.val,v5.val,v6.val]) r225 ⟨z3.2.2.1, z3.2.1, z5.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.expr_binary_op_3_3 v4 v5 v6) v7) := ⟨⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3))))))), i2, (@total_expr_binary_op_3_3 v4 v5 v6 (Witness.total v4 rfl) (first (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3))) (first (rest (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3))))))))).2⟩, ⟨z5.1, before.2.1, z6⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z9 : Free v7.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_assign_3'_2 (@F.res_normal_1 v3) v7).val := assembled (k:="expr_assign_3'") (xs:=[(@F.res_normal_1 v3).val,v7.val]) r219 ⟨z3.1, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_assign_3'_2 v3 v7) v8) := ⟨⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3))))))), i2, (@total_expr_assign_3'_2 (@F.res_normal_1 v3) v7 (first (inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3)) d1).2⟩, ⟨z5.1, before.2.1, z10⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z13 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_3'_2 (@F.res_normal_1 v4) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] := projected (k:="expr_assign_3'") (xs:=[(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val]) r219 i3 before.2.2
    have z5 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (rest (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))) z3.2.1
    have z6 : FreeList [(@F.resvalue_value_1 v3).val] := @expose_res_normal_1 (@F.resvalue_value_1 v3) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (rest (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))))) z5.2.1
    have z7 : FreeList [v3.val] := @expose_resvalue_value_1 v3 (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (rest (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))))))) z6.1
    have z8 : Free (@F.ret_2 .t_value v1 v3).val := @make_ret_2 .t_value v1 v3 z5.1 z7.1
    have z9 : Free (@F.expr_assign_4_2 (@F.res_normal_1 v4) (@F.ret_2 .t_value v1 v3)).val := assembled (k:="expr_assign_4") (xs:=[(@F.res_normal_1 v4).val,(@F.ret_2 .t_value v1 v3).val]) r220 ⟨z3.1, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.expr_assign_4_2 v4 (F.ret_2 v1 v3)) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (rest (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))), i2, (@total_expr_assign_4_2 (@F.res_normal_1 v4) (@F.ret_2 .t_value v1 v3) (first (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)) (@total_ret_2 .t_value v1 v3 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (rest (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))) (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (rest (inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))))))))).2).2⟩, ⟨z5.1, before.2.1, z9⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z12 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z12⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.expr_assign_4_2 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] := projected (k:="expr_assign_4") (xs:=[(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val]) r220 i3 before.2.2
    have z4 : FreeList [v3.val] := @expose_res_normal_1 v3 (first (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3)) z3.1
    have z5 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_value v1 v4 (first (rest (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3))) z3.2.1
    have z6 : Free (@F.spec_put_value_2 v3 v4).val := assembled (k:="spec_put_value") (xs:=[v3.val,v4.val]) r855 ⟨z4.1, z5.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_put_value_2 v3 v4) v5) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3))))), i2, (@total_spec_put_value_2 v3 v4 (first (inputs "res_normal" [v3.val] (first (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3)))) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3))))))).2⟩, ⟨z5.1, before.2.1, z6⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z9 : Free v5.val := (firstChild prior h1).2
    have z10 : Free (@F.expr_assign_5_2 v4 v5).val := assembled (k:="expr_assign_5") (xs:=[v4.val,v5.val]) r221 ⟨z5.2.1, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.expr_assign_5_2 v4 v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3))))), i2, (@total_expr_assign_5_2 v4 v5 (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3)))))) d1).2⟩, ⟨z5.1, before.2.1, z10⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z13 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 entry before _prior => by
    have i3 : (@F.expr_assign_5_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] := projected (k:="expr_assign_5") (xs:=[v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r221 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v3).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v3) (first (rest (inputs "expr_assign_5" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))) z3.2.1
    have z6 : Free (@F.resvalue_value_1 v4).val := @make_resvalue_value_1 v4 z3.1
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 v4)).val := @make_res_normal_1 (@F.resvalue_value_1 v4) z6
    have z8 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) z4.1 z7
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (rest (inputs "expr_assign_5" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 v4) (@total_resvalue_value_1 v4 (first (inputs "expr_assign_5" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))).2).2).2, z8⟩, noMore⟩)
  (fun v0 _v1 v2 v3 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.expr_binary_op_3_3 (@F.binary_op_coma_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.binary_op_coma_0).val,v2.val,v3.val] := projected (k:="expr_binary_op_3") (xs:=[(@F.binary_op_coma_0).val,v2.val,v3.val]) r225 i3 before.2.2
    have z4 : Free (@F.resvalue_value_1 v3).val := @make_resvalue_value_1 v3 z3.2.2.1
    have z5 : Free (@F.res_normal_1 (@F.resvalue_value_1 v3)).val := @make_res_normal_1 (@F.resvalue_value_1 v3) z4
    have z6 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) before.1 z5
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) i1 (@total_res_normal_1 (@F.resvalue_value_1 v3) (@total_resvalue_value_1 v3 (first (rest (rest (inputs "expr_binary_op_3" [(@F.binary_op_coma_0).val,v2.val,v3.val] i3))))).2).2).2, z6⟩, noMore⟩)
  (fun _v0 _v1 v2 entry before _prior => by
    have i3 : (@F.spec_returns_1 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="spec_returns") (xs:=[v2.val]) r856 i3 before.2.2
    exact ⟨⟨(first (inputs "spec_returns" [v2.val] i3)), z3.1⟩, noMore⟩)
  (fun v0 _v1 v2 v3 v4 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_prim_new_object_1 (@F.prim_bool_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prim_bool_1 v2).val] := projected (k:="spec_prim_new_object") (xs:=[(@F.prim_bool_1 v2).val]) r850 i3 before.2.2
    have z4 : Free (@F.lit8).val := bounded_string (@F.lit8) (@total_lit8).2
    have z5 : Free (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)).val := @make_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) z4
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 v2)).val := @make_value_prim_1 (@F.prim_bool_1 v2) z3.1
    have z7 : Free (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))).val := @make_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) z5 z6
    have z8 : Free (@F.object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)))).val := @make_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2).2 (@total_value_prim_1 (@F.prim_bool_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_bool_1 v2).val] i3))).2 (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2) before.1 z7
    have z9 : Free (@F.sym42 .t_object_loc .t_state v4 v3).val := moved g1 z8
    have z10 : FreeList [v4.val,v3.val] := projected (k:=",") (xs:=[v4.val,v3.val]) r42 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2).2 (@total_value_prim_1 (@F.prim_bool_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_bool_1 v2).val] i3))).2 (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2)) z9
    have z11 : Free (@F.value_object_1 v4).val := @make_value_object_1 v4 z10.1
    have z12 : Free (@F.resvalue_value_1 (@F.value_object_1 v4)).val := @make_resvalue_value_1 (@F.value_object_1 v4) z11
    have z13 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) z12
    have z14 : Free (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val := @make_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) z10.2.1 z13
    exact ⟨⟨(@total_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (rest (inputs "," [v4.val,v3.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2).2 (@total_value_prim_1 (@F.prim_bool_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_bool_1 v2).val] i3))).2 (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2, z14⟩, noMore⟩)
  (fun v0 _v1 v2 v3 v4 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_prim_new_object_1 (@F.prim_number_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prim_number_1 v2).val] := projected (k:="spec_prim_new_object") (xs:=[(@F.prim_number_1 v2).val]) r850 i3 before.2.2
    have z4 : Free (@F.lit11).val := bounded_string (@F.lit11) (@total_lit11).2
    have z5 : Free (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)).val := @make_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) z4
    have z6 : Free (@F.value_prim_1 (@F.prim_number_1 v2)).val := @make_value_prim_1 (@F.prim_number_1 v2) z3.1
    have z7 : Free (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2))).val := @make_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2)) z5 z6
    have z8 : Free (@F.object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2)))).val := @make_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2))) (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2).2 (@total_value_prim_1 (@F.prim_number_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_number_1 v2).val] i3))).2 (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2) before.1 z7
    have z9 : Free (@F.sym42 .t_object_loc .t_state v4 v3).val := moved g1 z8
    have z10 : FreeList [v4.val,v3.val] := projected (k:=",") (xs:=[v4.val,v3.val]) r42 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2).2 (@total_value_prim_1 (@F.prim_number_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_number_1 v2).val] i3))).2 (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2)) z9
    have z11 : Free (@F.value_object_1 v4).val := @make_value_object_1 v4 z10.1
    have z12 : Free (@F.resvalue_value_1 (@F.value_object_1 v4)).val := @make_resvalue_value_1 (@F.value_object_1 v4) z11
    have z13 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) z12
    have z14 : Free (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val := @make_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) z10.2.1 z13
    exact ⟨⟨(@total_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (rest (inputs "," [v4.val,v3.val] (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2).2 (@total_value_prim_1 (@F.prim_number_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_number_1 v2).val] i3))).2 (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)) (@total_resvalue_value_1 (@F.value_object_1 v4) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2).2).2, z14⟩, noMore⟩)
  (fun v0 _v1 v2 v3 v4 v5 g1 g2 entry before _prior => by
    have i3 : (@F.spec_prim_new_object_1 (@F.prim_string_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prim_string_1 v2).val] := projected (k:="spec_prim_new_object") (xs:=[(@F.prim_string_1 v2).val]) r850 i3 before.2.2
    have z5 : Free (@F.lit13).val := bounded_string (@F.lit13) (@total_lit13).2
    have z6 : Free (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)).val := @make_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13) z5
    have z7 : Free (@F.builtin_get_own_prop_string_0).val := assembled (k:="builtin_get_own_prop_string") (xs:=[]) r133 trivial
    have z8 : Free (@F.object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0)).val := @make_object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0) z6 z7
    have z9 : Free (@F.value_prim_1 (@F.prim_string_1 v2)).val := @make_value_prim_1 (@F.prim_string_1 v2) z3.1
    have z10 : Free (@F.object_with_primitive_value_2 (@F.object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0)) (@F.value_prim_1 (@F.prim_string_1 v2))).val := @make_object_with_primitive_value_2 (@F.object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0)) (@F.value_prim_1 (@F.prim_string_1 v2)) z8 z9
    have z11 : Free (@F.object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0)) (@F.value_prim_1 (@F.prim_string_1 v2)))).val := @make_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0)) (@F.value_prim_1 (@F.prim_string_1 v2))) (transfer g1.symm (@total_sym42 .t_object_loc .t_state v5 v3 (Witness.total v5 rfl) (first (inputs "object_set_property" [v3.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))).val,v4.val] (positive g2)))).2) before.1 z10
    have z12 : Free (@F.sym42 .t_object_loc .t_state v5 v3).val := moved g1 z11
    have z13 : FreeList [v5.val,v3.val] := projected (k:=",") (xs:=[v5.val,v3.val]) r42 (@total_sym42 .t_object_loc .t_state v5 v3 (Witness.total v5 rfl) (first (inputs "object_set_property" [v3.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))).val,v4.val] (positive g2)))).2 z12
    have z14 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))) (first (inputs "value_prim" [(@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))).val] (first (inputs "attributes_data_intro_constant" [(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))).val] (first (inputs "attributes_data_of" [(@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))))).val] (first (rest (rest (rest (inputs "object_set_property" [v3.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))).val,v4.val] (positive g2))))))))))))
    have z15 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))) z14
    have z16 : Free (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))))).val := @make_attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))) (first (inputs "attributes_data_of" [(@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))))).val] (first (rest (rest (rest (inputs "object_set_property" [v3.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))).val,v4.val] (positive g2)))))))) z15
    have z17 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))).val := @make_attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2))))) z16
    have z18 : Free v4.val := written v3 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))) v4 g2 z13.2.1 z17
    have z19 : Free (@F.value_object_1 v5).val := @make_value_object_1 v5 z13.1
    have z20 : Free (@F.resvalue_value_1 (@F.value_object_1 v5)).val := @make_resvalue_value_1 (@F.value_object_1 v5) z19
    have z21 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) z20
    have z22 : Free (@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)))).val := @make_out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) z18 z21
    exact ⟨⟨(@total_out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) (first (rest (rest (rest (rest (inputs "object_set_property" [v3.val,v5.val,(@F.lit27).val,(@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))).val,v4.val] (positive g2))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5)) (@total_resvalue_value_1 (@F.value_object_1 v5) (@total_value_object_1 v5 (Witness.total v5 rfl)).2).2).2).2, z22⟩, noMore⟩)
  (fun v0 _v1 v2 v3 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_to_primitive_2 (@F.value_prim_1 v2) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_prim_1 v2).val,v3.val] := projected (k:="spec_to_primitive") (xs:=[(@F.value_prim_1 v2).val,v3.val]) r895 i3 before.2.2
    have z5 : Free (@F.resvalue_value_1 (@F.value_prim_1 v2)).val := @make_resvalue_value_1 (@F.value_prim_1 v2) z3.1
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v2))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v2)) z5
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v2)))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v2))) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v2)) (@total_resvalue_value_1 (@F.value_prim_1 v2) (first (inputs "spec_to_primitive" [(@F.value_prim_1 v2).val,v3.val] i3))).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [(@F.value_object_1 v2).val,v3.val] := projected (k:="spec_to_primitive") (xs:=[(@F.value_object_1 v2).val,v3.val]) r895 (@total_spec_to_primitive_2 (@F.value_object_1 v2) v3 (@total_value_object_1 v2 (Witness.total v2 rfl)).2 (Witness.total v3 rfl)).2 before.2.2
    have z4 : Free v2.val := bounded_object_loc v2 (Witness.total v2 rfl)
    have z5 : Free (@F.spec_object_default_value_2 v2 v3).val := assembled (k:="spec_object_default_value") (xs:=[v2.val,v3.val]) r780 ⟨z4, z3.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_default_value_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_object_default_value_2 v2 v3 (Witness.total v2 rfl) (Witness.total v3 rfl)).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z8 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 g1 entry before _prior => by
    have scope : Visible.Scope (.expr v0 v1 (F.spec_to_boolean_1 v2) (F.out_ter_2 v0 v3)) := before_scope before
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_to_boolean_1 v2).val.ok = true := entry.2.2
    have z7 : Free (@F.prim_bool_1 v3).val := bounded_prim (@F.prim_bool_1 v3) (SiteModel.Rep.clean (primBool v3 (transferRep g1 (Visible.convert v2 (first (inputs "spec_to_boolean" [v2.val] i3)) (scope i3 v2 rfl)))))
    have z8 : Free (@F.value_prim_1 (@F.prim_bool_1 v3)).val := @make_value_prim_1 (@F.prim_bool_1 v3) z7
    have z9 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) z8
    have z10 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) z9
    have z11 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) before.1 z10
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 v3) (primBool v3 (transferRep g1 (Visible.convert v2 (first (inputs "spec_to_boolean" [v2.val] i3)) (scope i3 v2 rfl))))))).2).2).2, z11⟩, noMore⟩)
  (fun v0 _v1 v2 v3 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_to_number_1 (@F.value_prim_1 v2)).val.ok = true := entry.2.2
    have z7 : Free (@F.prim_number_1 v3).val := bounded_prim (@F.prim_number_1 v3) (@total_prim_number_1 v3 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v2 (Stored.primitiveFits v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_number" [(@F.value_prim_1 v2).val] i3))))); exact (@total_convert_prim_to_number_1 v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_number" [(@F.value_prim_1 v2).val] i3)))) w_0_0 w_0_1).2))).2
    have z8 : Free (@F.value_prim_1 (@F.prim_number_1 v3)).val := @make_value_prim_1 (@F.prim_number_1 v3) z7
    have z9 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)) z8
    have z10 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))) z9
    have z11 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) before.1 z10
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)) (@total_value_prim_1 (@F.prim_number_1 v3) (@total_prim_number_1 v3 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v2 (Stored.primitiveFits v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_number" [(@F.value_prim_1 v2).val] i3))))); exact (@total_convert_prim_to_number_1 v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_number" [(@F.value_prim_1 v2).val] i3)))) w_0_0 w_0_1).2))).2).2).2).2).2, z11⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [(@F.value_object_1 v2).val] := projected (k:="spec_to_number") (xs:=[(@F.value_object_1 v2).val]) r891 (@total_spec_to_number_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2 before.2.2
    have z4 : Free (@F.preftype_number_0).val := bounded_preftype (@F.preftype_number_0) (@total_preftype_number_0).2
    have z5 : Free (@F.Some_1 .t_preftype (@F.preftype_number_0)).val := assembled (k:="Some") (xs:=[(@F.preftype_number_0).val]) r70 ⟨z4, trivial⟩
    have z6 : Free (@F.spec_to_primitive_2 (@F.value_object_1 v2) (@F.Some_1 .t_preftype (@F.preftype_number_0))).val := assembled (k:="spec_to_primitive") (xs:=[(@F.value_object_1 v2).val,(@F.Some_1 .t_preftype (@F.preftype_number_0)).val]) r895 ⟨z3.1, z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_number_0))) v3) := ⟨⟨i1, i2, (@total_spec_to_primitive_2 (@F.value_object_1 v2) (@F.Some_1 .t_preftype (@F.preftype_number_0)) (@total_value_object_1 v2 (Witness.total v2 rfl)).2 (@total_Some_1 .t_preftype (@F.preftype_number_0) (@total_preftype_number_0).2).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z9 : Free v3.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_to_number_1_1 v3).val := assembled (k:="spec_to_number_1") (xs:=[v3.val]) r892 ⟨z9, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_number_1_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_to_number_1_1 v3 d1).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z13 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 g1 entry before _prior => by
    have i3 : (@F.spec_to_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] := projected (k:="spec_to_number_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val]) r892 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))) (first (inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)) z3.1
    have z10 : Free (@F.prim_number_1 v4).val := bounded_prim (@F.prim_number_1 v4) (@total_prim_number_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v3 (Stored.primitiveFits v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))))))))))); exact (@total_convert_prim_to_number_1 v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3))))))))))) w_0_0 w_0_1).2))).2
    have z11 : Free (@F.value_prim_1 (@F.prim_number_1 v4)).val := @make_value_prim_1 (@F.prim_number_1 v4) z10
    have z12 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) z11
    have z13 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) z12
    have z14 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) z4.1 z13
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) (@total_value_prim_1 (@F.prim_number_1 v4) (@total_prim_number_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v3 (Stored.primitiveFits v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))))))))))); exact (@total_convert_prim_to_number_1 v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3))))))))))) w_0_0 w_0_1).2))).2).2).2).2).2, z14⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_integer_1 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="spec_to_integer") (xs:=[v2.val]) r888 i3 before.2.2
    have z4 : Free (@F.spec_to_number_1 v2).val := assembled (k:="spec_to_number") (xs:=[v2.val]) r891 ⟨z3.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_to_number_1 v2 (first (inputs "spec_to_integer" [v2.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z7 : Free v3.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_to_integer_1_1 v3).val := assembled (k:="spec_to_integer_1") (xs:=[v3.val]) r889 ⟨z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_integer_1_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_to_integer_1_1 v3 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z11 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 g1 entry before _prior => by
    have i3 : (@F.spec_to_integer_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] := projected (k:="spec_to_integer_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val]) r889 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) (first (inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)) z3.1
    have z10 : Free (@F.prim_number_1 v4).val := bounded_prim (@F.prim_number_1 v4) (@total_prim_number_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber v3 (Stored.numberFits v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))))))))))))); exact (@total_convert_number_to_integer_1 v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))))))))))))) w_0_0 w_0_1).2))).2
    have z11 : Free (@F.value_prim_1 (@F.prim_number_1 v4)).val := @make_value_prim_1 (@F.prim_number_1 v4) z10
    have z12 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) z11
    have z13 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) z12
    have z14 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) z4.1 z13
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)) (@total_value_prim_1 (@F.prim_number_1 v4) (@total_prim_number_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapeNumber v3 (Stored.numberFits v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))))))))))))); exact (@total_convert_number_to_integer_1 v3 (first (inputs "prim_number" [v3.val] (first (inputs "value_prim" [(@F.prim_number_1 v3).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v3)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))).val] (first (inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))))))))))))) w_0_0 w_0_1).2))).2).2).2).2).2, z14⟩, noMore⟩)
  (fun v0 _v1 v2 v3 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_to_string_1 (@F.value_prim_1 v2)).val.ok = true := entry.2.2
    have z7 : Free (@F.prim_string_1 v3).val := bounded_prim (@F.prim_string_1 v3) (@total_prim_string_1 v3 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v2 (Stored.primitiveFits v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_string" [(@F.value_prim_1 v2).val] i3))))); exact (@total_convert_prim_to_string_1 v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_string" [(@F.value_prim_1 v2).val] i3)))) w_0_0 w_0_1).2))).2
    have z8 : Free (@F.value_prim_1 (@F.prim_string_1 v3)).val := @make_value_prim_1 (@F.prim_string_1 v3) z7
    have z9 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)) z8
    have z10 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))) z9
    have z11 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))) before.1 z10
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)) (@total_value_prim_1 (@F.prim_string_1 v3) (@total_prim_string_1 v3 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v2 (Stored.primitiveFits v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_string" [(@F.value_prim_1 v2).val] i3))))); exact (@total_convert_prim_to_string_1 v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_string" [(@F.value_prim_1 v2).val] i3)))) w_0_0 w_0_1).2))).2).2).2).2).2, z11⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [(@F.value_object_1 v2).val] := projected (k:="spec_to_string") (xs:=[(@F.value_object_1 v2).val]) r898 (@total_spec_to_string_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2 before.2.2
    have z4 : Free (@F.preftype_string_0).val := bounded_preftype (@F.preftype_string_0) (@total_preftype_string_0).2
    have z5 : Free (@F.Some_1 .t_preftype (@F.preftype_string_0)).val := assembled (k:="Some") (xs:=[(@F.preftype_string_0).val]) r70 ⟨z4, trivial⟩
    have z6 : Free (@F.spec_to_primitive_2 (@F.value_object_1 v2) (@F.Some_1 .t_preftype (@F.preftype_string_0))).val := assembled (k:="spec_to_primitive") (xs:=[(@F.value_object_1 v2).val,(@F.Some_1 .t_preftype (@F.preftype_string_0)).val]) r895 ⟨z3.1, z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_string_0))) v3) := ⟨⟨i1, i2, (@total_spec_to_primitive_2 (@F.value_object_1 v2) (@F.Some_1 .t_preftype (@F.preftype_string_0)) (@total_value_object_1 v2 (Witness.total v2 rfl)).2 (@total_Some_1 .t_preftype (@F.preftype_string_0) (@total_preftype_string_0).2).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z9 : Free v3.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_to_string_1_1 v3).val := assembled (k:="spec_to_string_1") (xs:=[v3.val]) r899 ⟨z9, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_to_string_1_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_to_string_1_1 v3 d1).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z13 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 g1 entry before _prior => by
    have i3 : (@F.spec_to_string_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] := projected (k:="spec_to_string_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val]) r899 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))) (first (inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)) z3.1
    have z10 : Free (@F.prim_string_1 v4).val := bounded_prim (@F.prim_string_1 v4) (@total_prim_string_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v3 (Stored.primitiveFits v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))))))))))); exact (@total_convert_prim_to_string_1 v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3))))))))))) w_0_0 w_0_1).2))).2
    have z11 : Free (@F.value_prim_1 (@F.prim_string_1 v4)).val := @make_value_prim_1 (@F.prim_string_1 v4) z10
    have z12 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) z11
    have z13 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) z12
    have z14 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) z4.1 z13
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapePrim v3 (Stored.primitiveFits v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))))))))))); exact (@total_convert_prim_to_string_1 v3 (first (inputs "value_prim" [v3.val] (first (inputs "resvalue_value" [(@F.value_prim_1 v3).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 v3)).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))).val] (first (inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3))))))))))) w_0_0 w_0_1).2))).2).2).2).2).2, z14⟩, noMore⟩)
  (fun v0 v1 _v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_object_1 (@F.value_prim_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_prim_1 v2).val] := projected (k:="spec_to_object") (xs:=[(@F.value_prim_1 v2).val]) r894 i3 before.2.2
    have z4 : FreeList [v2.val] := @expose_value_prim_1 v2 (first (inputs "spec_to_object" [(@F.value_prim_1 v2).val] i3)) z3.1
    have z5 : Free (@F.spec_prim_new_object_1 v2).val := assembled (k:="spec_prim_new_object") (xs:=[v2.val]) r850 ⟨z4.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_prim_new_object_1 v2) v3) := ⟨⟨i1, i2, (@total_spec_prim_new_object_1 v2 (first (inputs "value_prim" [v2.val] (first (inputs "spec_to_object" [(@F.value_prim_1 v2).val] i3))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
