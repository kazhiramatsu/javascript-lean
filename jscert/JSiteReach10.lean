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

theorem transferFamily10 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family10 cfg g xs) : Transfer base g xs :=
  Execution.Family10.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_equal_2 v2 v3) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_equal_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_equal") (xs:=[v2.val,v3.val]) r713 marker713))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_equal_2 v2 v3) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_equal_2 v2 v3) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_equal_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_equal") (xs:=[v2.val,v3.val]) r713 marker713))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_equal_2 v2 v3) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_binary_op_disequal_1_1 v4) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_binary_op_disequal_1_1 v4) v5) := ⟨origin.1, (.inl ((node (k:="expr_binary_op_disequal_1") (xs:=[v4.val]) r228 marker228 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_binary_op_disequal_1_1 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.expr_binary_op_disequal_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) (Site.first (Site.inputs "expr_binary_op_disequal_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3))).mp (availableSlot ((readNode (k:="expr_binary_op_disequal_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val]) r228 marker228 i3) origin.2).1 (Site.first (Site.inputs "expr_binary_op_disequal_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_equal_1_4 v4 v5 v2 v3) v6) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_equal_1_4 v4 v5 v2 v3) v6) := ⟨origin.1, (.inl (neutral (k:="spec_equal_1") (xs:=[v4.val,v5.val,v2.val,v3.val]) r714 marker714))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_equal_1_4 v4 v5 v2 v3) v6) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 _v1 _v2 _v3 _v4 v5 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _gextra1 _entry _result origin prior => by
    have z3 : Control base v6.val := equalControl g1 (chooseControl ((v4 = (F.type_null_0)) ∧ (v5 = (F.type_undef_0))) (@F.spec_equal_2_1 (@F.true_0)) (choose ((v4 = (F.type_undef_0)) ∧ (v5 = (F.type_null_0))) (F.spec_equal_2_1 (F.true_0)) (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))))))) (neutral (k:="spec_equal_2") (xs:=[(@F.true_0).val]) r715 marker715) (chooseControl ((v4 = (F.type_undef_0)) ∧ (v5 = (F.type_null_0))) (@F.spec_equal_2_1 (@F.true_0)) (choose ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))))) (neutral (k:="spec_equal_2") (xs:=[(@F.true_0).val]) r715 marker715) (chooseControl ((v4 = (F.type_number_0)) ∧ (v5 = (F.type_string_0))) (@F.spec_equal_3_3 v2 (@F.spec_to_number_0) v3) (choose ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))))) (neutral (k:="spec_equal_3") (xs:=[v2.val,(@F.spec_to_number_0).val,v3.val]) r716 marker716) (chooseControl ((v4 = (F.type_string_0)) ∧ (v5 = (F.type_number_0))) (@F.spec_equal_3_3 v3 (@F.spec_to_number_0) v2) (choose (v4 = (F.type_bool_0)) (F.spec_equal_3_3 v3 (F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))))) (neutral (k:="spec_equal_3") (xs:=[v3.val,(@F.spec_to_number_0).val,v2.val]) r716 marker716) (chooseControl (v4 = (F.type_bool_0)) (@F.spec_equal_3_3 v3 (@F.spec_to_number_0) v2) (choose (v5 = (F.type_bool_0)) (F.spec_equal_3_3 v2 (F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))))) (neutral (k:="spec_equal_3") (xs:=[v3.val,(@F.spec_to_number_0).val,v2.val]) r716 marker716) (chooseControl (v5 = (F.type_bool_0)) (@F.spec_equal_3_3 v2 (@F.spec_to_number_0) v3) (choose (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (F.spec_equal_3_3 v2 (F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0)))) (neutral (k:="spec_equal_3") (xs:=[v2.val,(@F.spec_to_number_0).val,v3.val]) r716 marker716) (chooseControl (((v4 = (F.type_string_0)) ∨ (v4 = (F.type_number_0))) ∧ (v5 = (F.type_object_0))) (@F.spec_equal_3_3 v2 (@F.spec_to_primitive_auto_0) v3) (choose ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (F.spec_equal_3_3 v3 (F.spec_to_primitive_auto_0) v2) (F.spec_equal_2_1 (F.false_0))) (neutral (k:="spec_equal_3") (xs:=[v2.val,(@F.spec_to_primitive_auto_0).val,v3.val]) r716 marker716) (chooseControl ((v4 = (F.type_object_0)) ∧ ((v5 = (F.type_string_0)) ∨ (v5 = (F.type_number_0)))) (@F.spec_equal_3_3 v3 (@F.spec_to_primitive_auto_0) v2) (@F.spec_equal_2_1 (@F.false_0)) (neutral (k:="spec_equal_3") (xs:=[v3.val,(@F.spec_to_primitive_auto_0).val,v2.val]) r716 marker716) (neutral (k:="spec_equal_2") (xs:=[(@F.false_0).val]) r715 marker715)))))))))
    have p2 : Post base (.expr v0 v1 v6 v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 v6 v7) := ⟨origin.1, (.inl z3)⟩
    have d2 : Return base (.expr v0 v1 v6 v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.alt0 v4 v3) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.alt0 v4 v3) v5) := ⟨origin.1, (.inl (Reach.alt0 v4 v3 p1.1.2.2))⟩
    have d1 : Return base (.expr v0 v1 (F.alt0 v4 v3) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_equal_4_2 v2 v5) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_equal_4_2 v2 v5) v6) := ⟨origin.1, (.inl ((node (k:="spec_equal_4") (xs:=[v2.val,v5.val]) r717 marker717 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_equal_4_2 v2 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_equal_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_equal_4") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r717 marker717 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_equal_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_equal_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_equal_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_equal") (xs:=[v3.val,v4.val]) r713 marker713))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_equal_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 _v3 v4 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 _v2 _v3 v4 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_to_int32_1 v4) v6) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_int32_1 v4) v6) := ⟨origin.1, (.inl (neutral (k:="spec_to_int32") (xs:=[v4.val]) r886 marker886))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_int32_1 v4) v6) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.expr_bitwise_op_1_3 v3 v6 v5) v7) := later prior
    have h3 : Entry base (.expr v0 v1 (F.expr_bitwise_op_1_3 v3 v6 v5) v7) := ⟨origin.1, (.inl ((node (k:="expr_bitwise_op_1") (xs:=[v3.val,v6.val,v5.val]) r230 marker230 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.expr_bitwise_op_1_3 v3 v6 v5) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.expr_bitwise_op_1_3 v3 (@F.ret_2 .t_int v1 v4) v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3)))).mp (availableSlot ((readNode (k:="expr_bitwise_op_1") (xs:=[v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val]) r230 marker230 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_bitwise_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))))
    have p1 : Post base (.spec v1 v2 (F.spec_to_int32_1 v5) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_int32_1 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_to_int32") (xs:=[v5.val]) r886 marker886))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_int32_1 v5) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_bitwise_op_2_3 v3 v4 v6) v7) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_bitwise_op_2_3 v3 v4 v6) v7) := ⟨z3, (.inl ((node (k:="expr_bitwise_op_2") (xs:=[v3.val,v4.val,v6.val]) r231 marker231 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_bitwise_op_2_3 v3 v4 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 _g1 entry result origin _prior => by
    have i3 : (@F.expr_bitwise_op_2_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))))).mp (availableSlot ((readNode (k:="expr_bitwise_op_2") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val]) r231 marker231 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_bitwise_op_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) result).mpr z3), noMore⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v4) v6) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v4) v6) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v4.val]) r724 marker724))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v4) v6) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.expr_lazy_op_1_3 v3 v6 v5) v7) := later prior
    have h3 : Entry base (.expr v0 v1 (F.expr_lazy_op_1_3 v3 v6 v5) v7) := ⟨origin.1, (.inl ((node (k:="expr_lazy_op_1") (xs:=[v3.val,v6.val,v5.val]) r253 marker253 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.expr_lazy_op_1_3 v3 v6 v5) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.expr_lazy_op_1_3 v3 (@F.ret_2 .t_value v1 v5) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3)))).mp (availableSlot ((readNode (k:="expr_lazy_op_1") (xs:=[v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val]) r253 marker253 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_lazy_op_1" [v3.val,(@F.ret_2 .t_value v1 v5).val,v4.val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_to_boolean_1 v5) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_to_boolean_1 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_to_boolean") (xs:=[v5.val]) r864 marker864))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_to_boolean_1 v5) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_lazy_op_2_4 v3 v5 v6 v4) v7) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_lazy_op_2_4 v3 v5 v6 v4) v7) := ⟨z3, (.inl ((node (k:="expr_lazy_op_2") (xs:=[v3.val,v5.val,v6.val,v4.val]) r254 marker254 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_lazy_op_2_4 v3 v5 v6 v4) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 _g1 entry result origin _prior => by
    have i3 : (@F.expr_lazy_op_2_4 v3 v6 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))) v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (Site.first (Site.rest (Site.rest (Site.inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] i3))))).mp (availableSlot ((readNode (k:="expr_lazy_op_2") (xs:=[v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val]) r254 marker254 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_lazy_op_2" [v3.val,v6.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val,v5.val] i3)))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry _result origin prior => by
    have i3 : (@F.expr_lazy_op_2_4 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))) v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (Site.first (Site.rest (Site.rest (Site.inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] i3))))).mp (availableSlot ((readNode (k:="expr_lazy_op_2") (xs:=[v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val]) r254 marker254 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_lazy_op_2" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val,v6.val] i3)))))
    have p2 : Post base (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v6.val]) r724 marker724))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.expr_lazy_op_2_1_1 v7) v8) := later prior
    have h3 : Entry base (.expr v1 v2 (F.expr_lazy_op_2_1_1 v7) v8) := ⟨z3, (.inl ((node (k:="expr_lazy_op_2_1") (xs:=[v7.val]) r255 marker255 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.expr_lazy_op_2_1_1 v7) v8) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.expr_lazy_op_2_1_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.inputs "expr_lazy_op_2_1" [(@F.ret_2 .t_value v1 v3).val] i3))).mp (availableSlot ((readNode (k:="expr_lazy_op_2_1") (xs:=[(@F.ret_2 .t_value v1 v3).val]) r255 marker255 i3) origin.2).1 (Site.first (Site.inputs "expr_lazy_op_2_1" [(@F.ret_2 .t_value v1 v3).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value_conv") (xs:=[(@F.spec_to_boolean_0).val,v2.val]) r726 marker726))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_conv_2 (F.spec_to_boolean_0) v2) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_conditional_1_3 v5 v3 v4) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_conditional_1_3 v5 v3 v4) v6) := ⟨origin.1, (.inl ((node (k:="expr_conditional_1") (xs:=[v5.val,v3.val,v4.val]) r239 marker239 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_conditional_1_3 v5 v3 v4) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry _result origin prior => by
    have i3 : (@F.expr_conditional_1_3 (@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))) v5 v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.value v1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (Site.first (Site.inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] i3))).mp (availableSlot ((readNode (k:="expr_conditional_1") (xs:=[(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val]) r239 marker239 i3) origin.2).1 (Site.first (Site.inputs "expr_conditional_1" [(@F.vret_2 v1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val,v5.val,v6.val] i3)))
    have p2 : Post base (.spec v1 v2 (F.spec_expr_get_value_1 v3) v7) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_expr_get_value_1 v3) v7) := ⟨z3, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v3.val]) r724 marker724))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_expr_get_value_1 v3) v7) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.expr_conditional_2_1 v7) v8) := later prior
    have h3 : Entry base (.expr v1 v2 (F.expr_conditional_2_1 v7) v8) := ⟨z3, (.inl ((node (k:="expr_conditional_2") (xs:=[v7.val]) r240 marker240 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.expr_conditional_2_1 v7) v8) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.expr_conditional_2_1 (@F.ret_2 .t_value v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.inputs "expr_conditional_2" [(@F.ret_2 .t_value v1 v3).val] i3))).mp (availableSlot ((readNode (k:="expr_conditional_2") (xs:=[(@F.ret_2 .t_value v1 v3).val]) r240 marker240 i3) origin.2).1 (Site.first (Site.inputs "expr_conditional_2" [(@F.ret_2 .t_value v1 v3).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 v3 v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 v3 v6) := ⟨origin.1, (.inl (expression v3 p1.1.2.2))⟩
    have d1 : Return base (.expr v0 v1 v3 v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_assign_1_3 v6 v2 v4) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_assign_1_3 v6 v2 v4) v5) := ⟨origin.1, (.inl ((node (k:="expr_assign_1") (xs:=[v6.val,v2.val,v4.val]) r216 marker216 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_assign_1_3 v6 v2 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.None_0 .t_binary_op) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] i3))).mp (availableSlot ((readNode (k:="expr_assign_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val]) r216 marker216 i3) origin.2).1 (Site.first (Site.inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.None_0 .t_binary_op).val,v4.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v4.val]) r724 marker724))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_assign_4_2 v3 v5) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_assign_4_2 v3 v5) v6) := ⟨z3, (.inl ((node (k:="expr_assign_4") (xs:=[(@F.res_normal_1 v3).val,v5.val]) r220 marker220 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_assign_4_2 v3 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

theorem transferFamily11 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family11 cfg g xs) : Transfer base g xs :=
  Execution.Family11.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.expr_assign_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) (@F.Some_1 .t_binary_op v4) v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3))).mp (availableSlot ((readNode (k:="expr_assign_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val]) r216 marker216 i3) origin.2).1 (Site.first (Site.inputs "expr_assign_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,(@F.Some_1 .t_binary_op v4).val,v5.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_get_value_1 v3) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_get_value_1 v3) v6) := ⟨z3, (.inl (neutral (k:="spec_get_value") (xs:=[v3.val]) r762 marker762))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_get_value_1 v3) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_assign_2_4 v3 v6 v4 v5) v7) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_assign_2_4 v3 v6 v4 v5) v7) := ⟨z3, (.inl ((node (k:="expr_assign_2") (xs:=[(@F.res_normal_1 v3).val,v6.val,v4.val,v5.val]) r217 marker217 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_assign_2_4 v3 v6 v4 v5) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.expr_assign_2_4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5) v4 v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3)))).mp (availableSlot ((readNode (k:="expr_assign_2") (xs:=[(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val]) r217 marker217 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_assign_2" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val,v4.val,v6.val] i3))))
    have p1 : Post base (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v6.val]) r724 marker724))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_expr_get_value_1 v6) v7) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_assign_3_4 v3 v5 v4 v7) v8) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_assign_3_4 v3 v5 v4 v7) v8) := ⟨z3, (.inl ((node (k:="expr_assign_3") (xs:=[(@F.res_normal_1 v3).val,v5.val,v4.val,v7.val]) r218 marker218 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_assign_3_4 v3 v5 v4 v7) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.expr_assign_3_4 (@F.res_normal_1 v3) v5 v4 (@F.ret_2 .t_value v1 v6)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v6 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3)))))).mp (availableSlot ((readNode (k:="expr_assign_3") (xs:=[(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val]) r218 marker218 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_assign_3" [(@F.res_normal_1 v3).val,v5.val,v4.val,(@F.ret_2 .t_value v1 v6).val] i3))))))
    have p1 : Post base (.expr v1 v2 (F.expr_binary_op_3_3 v4 v5 v6) v7) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.expr_binary_op_3_3 v4 v5 v6) v7) := ⟨z3, (.inl (neutral (k:="expr_binary_op_3") (xs:=[v4.val,v5.val,v6.val]) r225 marker225))⟩
    have d1 : Return base (.expr v1 v2 (F.expr_binary_op_3_3 v4 v5 v6) v7) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_assign_3'_2 v3 v7) v8) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_assign_3'_2 v3 v7) v8) := ⟨z3, (.inl ((node (k:="expr_assign_3'") (xs:=[(@F.res_normal_1 v3).val,v7.val]) r219 marker219 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_assign_3'_2 v3 v7) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.expr_assign_3'_2 (@F.res_normal_1 v4) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (Site.first (Site.rest (Site.inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))).mp (availableSlot ((readNode (k:="expr_assign_3'") (xs:=[(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val]) r219 marker219 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_assign_3'" [(@F.res_normal_1 v4).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.expr_assign_4_2 v4 (F.ret_2 v1 v3)) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.expr_assign_4_2 v4 (F.ret_2 v1 v3)) v5) := ⟨z3, (.inl ((node (k:="expr_assign_4") (xs:=[(@F.res_normal_1 v4).val,(@F.ret_2 .t_value v1 v3).val]) r220 marker220 p1.1.2.2).mpr ⟨fun _ => ((Reach.returned v1 v3 (Site.first (Site.rest (Site.inputs "expr_assign_4" [(@F.res_normal_1 v4).val,(@F.ret_2 .t_value v1 v3).val] p1.1.2.2)))).mpr z3), trivial⟩))⟩
    have d1 : Return base (.expr v1 v2 (F.expr_assign_4_2 v4 (F.ret_2 v1 v3)) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.expr_assign_4_2 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="expr_assign_4") (xs:=[(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val]) r220 marker220 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_assign_4" [(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v4).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_put_value_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_put_value_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_put_value") (xs:=[v3.val,v4.val]) r855 marker855))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_put_value_2 v3 v4) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_assign_5_2 v4 v5) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_assign_5_2 v4 v5) v6) := ⟨z3, (.inl ((node (k:="expr_assign_5") (xs:=[v4.val,v5.val]) r221 marker221 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_assign_5_2 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.expr_assign_5_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.rest (Site.inputs "expr_assign_5" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))).mp (availableSlot ((readNode (k:="expr_assign_5") (xs:=[v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r221 marker221 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_assign_5" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) result).mpr z3), noMore⟩)
  (fun v0 _v1 _v2 v3 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr origin.1), noMore⟩)
  (fun _v0 _v1 v2 entry _result origin _prior => by
    have i3 : (@F.spec_returns_1 v2).val.ok = true := entry.2.2
    exact ⟨(availableSlot ((readNode (k:="spec_returns") (xs:=[v2.val]) r856 marker856 i3) origin.2).1 (Site.first (Site.inputs "spec_returns" [v2.val] i3))), noMore⟩)
  (fun v0 _v1 v2 v3 v4 g1 entry result origin _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_prim_new_object_1 (@F.prim_bool_1 v2)).val.ok = true := entry.2.2
    have z3 : Retains base v3.val := unpack v4 v3 (@F.object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)))) g1 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2).2 (@total_value_prim_1 (@F.prim_bool_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_bool_1 v2).val] i3))).2 (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) origin.1)
    exact ⟨((Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) result).mpr z3), noMore⟩)
  (fun v0 _v1 v2 v3 v4 g1 entry result origin _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_prim_new_object_1 (@F.prim_number_1 v2)).val.ok = true := entry.2.2
    have z3 : Retains base v3.val := unpack v4 v3 (@F.object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2)))) g1 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2).2 (@total_value_prim_1 (@F.prim_number_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_number_1 v2).val] i3))).2 (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v0 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v2))) origin.1)
    exact ⟨((Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) result).mpr z3), noMore⟩)
  (fun v0 _v1 v2 v3 v4 v5 g1 g2 entry result origin _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_prim_new_object_1 (@F.prim_string_1 v2)).val.ok = true := entry.2.2
    have z3 : Retains base v3.val := unpack v5 v3 (@F.object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0)) (@F.value_prim_1 (@F.prim_string_1 v2)))) g1 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 (@F.object_with_primitive_value_2 (@F.object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0)) (@F.value_prim_1 (@F.prim_string_1 v2))) i1 (@total_object_with_primitive_value_2 (@F.object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0)) (@F.value_prim_1 (@F.prim_string_1 v2)) (SiteModel.Rep.clean (ownGetterRep (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0) (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0)) (@total_prealloc_string_proto_0).2).2 (@total_lit13).2) (@total_builtin_get_own_prop_string_0).2)) (@total_value_prim_1 (@F.prim_string_1 v2) (first (inputs "spec_prim_new_object" [(@F.prim_string_1 v2).val] i3))).2 (getterObject (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0)) (@total_prealloc_string_proto_0).2).2 (@total_lit13).2) (@total_builtin_get_own_prop_string_0).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v0 (@F.object_with_primitive_value_2 (@F.object_with_get_own_property_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_string_proto_0))) (@F.lit13)) (@F.builtin_get_own_prop_string_0)) (@F.value_prim_1 (@F.prim_string_1 v2))) origin.1)
    have z4 : Retains base v4.val := Reach.write v3 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v2)))))) v4 g2 z3
    exact ⟨((Reach.outState v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) result).mpr z4), noMore⟩)
  (fun v0 _v1 v2 _v3 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v2))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_default_value_2 v2 v3) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_default_value_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_default_value") (xs:=[v2.val,v3.val]) r780 marker780))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_default_value_2 v2 v3) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 _v2 v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_number_0))) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_number_0))) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_primitive") (xs:=[(@F.value_object_1 v2).val,(@F.Some_1 .t_preftype (@F.preftype_number_0)).val]) r895 marker895))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_number_0))) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_to_number_1_1 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_number_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_to_number_1") (xs:=[v3.val]) r892 marker892 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_number_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.spec_to_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))) (Site.first (Site.inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3))).mp (availableSlot ((readNode (k:="spec_to_number_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val]) r892 marker892 i3) origin.2).1 (Site.first (Site.inputs "spec_to_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_number") (xs:=[v2.val]) r891 marker891))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_to_integer_1_1 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_integer_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_to_integer_1") (xs:=[v3.val]) r889 marker889 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_integer_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.spec_to_integer_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) (Site.first (Site.inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))).mp (availableSlot ((readNode (k:="spec_to_integer_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val]) r889 marker889 i3) origin.2).1 (Site.first (Site.inputs "spec_to_integer_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) result).mpr z3), noMore⟩)
  (fun v0 _v1 _v2 v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_string_0))) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_string_0))) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_primitive") (xs:=[(@F.value_object_1 v2).val,(@F.Some_1 .t_preftype (@F.preftype_string_0)).val]) r895 marker895))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_primitive_2 (F.value_object_1 v2) (F.Some_1 (F.preftype_string_0))) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_to_string_1_1 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_string_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_to_string_1") (xs:=[v3.val]) r899 marker899 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_string_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.spec_to_string_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3))) (Site.first (Site.inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3))).mp (availableSlot ((readNode (k:="spec_to_string_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val]) r899 marker899 i3) origin.2).1 (Site.first (Site.inputs "spec_to_string_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v3)))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) result).mpr z3), noMore⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_prim_new_object_1 v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_prim_new_object_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_prim_new_object") (xs:=[v2.val]) r850 marker850))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_prim_new_object_1 v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  step

end JsProof.JSCert.Typed.Reach
