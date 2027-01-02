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

theorem transferFamily06 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family06 cfg g xs) : Transfer base g xs :=
  Execution.Family06.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 _v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.expr_array_3_5_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7)))) (Site.first (Site.rest (Site.inputs "expr_array_3_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val] i3)))).mp (availableSlot ((readNode (k:="expr_array_3_5") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val]) r208 marker208 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_array_3_5" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v7))))).val,v4.val] i3))))
    have p1 : Post base (.expr v1 v2 (F.expr_array_3_3 v3 v4 (F.sym44)) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.expr_array_3_3 v3 v4 (F.sym44)) v6) := ⟨z3, (.inl (neutral (k:="expr_array_3") (xs:=[v3.val,v4.val,(@F.sym44).val]) r203 marker203))⟩
    have d1 : Return base (.expr v1 v2 (F.expr_array_3_3 v3 v4 (F.sym44)) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.expr_array_add_length_3 v3 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.rest (Site.rest (Site.inputs "expr_array_add_length" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3))))).mp (availableSlot ((readNode (k:="expr_array_add_length") (xs:=[v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val]) r209 marker209 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_array_add_length" [v3.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))))
    have p1 : Post base (.expr v0 v2 (F.expr_array_add_length_0_2 v3 v5) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.expr_array_add_length_0_2 v3 v5) v4) := ⟨z3, (.inl (neutral (k:="expr_array_add_length_0") (xs:=[v3.val,v5.val]) r210 marker210))⟩
    have d1 : Return base (.expr v0 v2 (F.expr_array_add_length_0_2 v3 v5) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_object_get") (xs:=[v2.val,(@F.lit27).val]) r828 marker828))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit27)) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_array_add_length_1_3 v2 v5 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_array_add_length_1_3 v2 v5 v3) v4) := ⟨origin.1, (.inl ((node (k:="expr_array_add_length_1") (xs:=[v2.val,v5.val,v3.val]) r211 marker211 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_array_add_length_1_3 v2 v5 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.expr_array_add_length_1_3 v3 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.rest (Site.inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))).mp (availableSlot ((readNode (k:="expr_array_add_length_1") (xs:=[v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r211 marker211 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_array_add_length_1" [v3.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))
    have p1 : Post base (.spec v1 v2 (F.spec_to_uint32_1 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_uint32_1 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_uint32") (xs:=[v4.val]) r901 marker901))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_uint32_1 v4) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_array_add_length_2_3 v3 v5 v7) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_array_add_length_2_3 v3 v5 v7) v6) := ⟨z3, (.inl ((node (k:="expr_array_add_length_2") (xs:=[v3.val,v5.val,v7.val]) r212 marker212 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_array_add_length_2_3 v3 v5 v7) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.expr_array_add_length_2_3 v3 (@F.ret_2 .t_int v1 v5) v7).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3)))).mp (availableSlot ((readNode (k:="expr_array_add_length_2") (xs:=[v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val]) r212 marker212 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_array_add_length_2" [v3.val,(@F.ret_2 .t_int v1 v5).val,v7.val] i3))))
    have p1 : Post base (.spec v1 v2 (F.spec_to_uint32_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v4) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_uint32_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v4) := ⟨z3, (.inl (neutral (k:="spec_to_uint32") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.sym40 v5 v7)))).val]) r901 marker901))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_uint32_1 (F.JsNumber_of_int_1 (F.sym40 v5 v7))) v4) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_array_add_length_3_2 v3 v4) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_array_add_length_3_2 v3 v4) v6) := ⟨z3, (.inl ((node (k:="expr_array_add_length_3") (xs:=[v3.val,v4.val]) r213 marker213 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_array_add_length_3_2 v3 v4) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.expr_array_add_length_3_2 v3 (@F.ret_2 .t_int v0 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v4 (Site.first (Site.rest (Site.inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] i3)))).mp (availableSlot ((readNode (k:="expr_array_add_length_3") (xs:=[v3.val,(@F.ret_2 .t_int v0 v4).val]) r213 marker213 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_array_add_length_3" [v3.val,(@F.ret_2 .t_int v0 v4).val] i3))))
    have p1 : Post base (.expr v0 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_false_0)) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_false_0)) v6) := ⟨z3, (.inl (neutral (k:="spec_object_put") (xs:=[v3.val,(@F.lit27).val,(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val,(@F.throw_false_0).val]) r844 marker844))⟩
    have d1 : Return base (.expr v0 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_false_0)) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v2 (F.expr_array_add_length_4_2 v3 v6) v5) := later prior
    have h2 : Entry base (.expr v0 v2 (F.expr_array_add_length_4_2 v3 v6) v5) := ⟨z3, (.inl ((node (k:="expr_array_add_length_4") (xs:=[v3.val,v6.val]) r214 marker214 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v2 (F.expr_array_add_length_4_2 v3 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _gextra1 entry result origin _prior => by
    have i3 : (@F.expr_array_add_length_4_2 v3 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v4 (Site.first (Site.rest (Site.inputs "expr_array_add_length_4" [v3.val,(@F.out_ter_2 v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="expr_array_add_length_4") (xs:=[v3.val,(@F.out_ter_2 v1 v4).val]) r214 marker214 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_array_add_length_4" [v3.val,(@F.out_ter_2 v1 v4).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_construct_prealloc") (xs:=[(@F.prealloc_object_0).val,(@F.nil_0 .t_value).val]) r666 marker666))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_construct_prealloc_2 (F.prealloc_object_0) (F.nil_0)) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_object_0_2 v3 v2) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_object_0_2 v3 v2) v4) := ⟨origin.1, (.inl ((node (k:="expr_object_0") (xs:=[v3.val,v2.val]) r262 marker262 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_object_0_2 v3 v2) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.expr_object_0_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "expr_object_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3))).mp (availableSlot ((readNode (k:="expr_object_0") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r262 marker262 i3) origin.2).1 (Site.first (Site.inputs "expr_object_0" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.expr_object_1_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.expr_object_1_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="expr_object_1") (xs:=[v3.val,v4.val]) r263 marker263))⟩
    have d1 : Return base (.expr v1 v2 (F.expr_object_1_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.expr_object_2_4 v3 v2 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.expr_object_2_4 v3 v2 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="expr_object_2") (xs:=[v3.val,v2.val,v5.val,v6.val]) r264 marker264))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_object_2_4 v3 v2 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v2.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_object_3_val_4 v3 v4 v6 v5) v7) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_object_3_val_4 v3 v4 v6 v5) v7) := ⟨origin.1, (.inl ((node (k:="expr_object_3_val") (xs:=[v3.val,v4.val,v6.val,v5.val]) r267 marker267 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_object_3_val_4 v3 v4 v6 v5) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry _result origin prior => by
    have i3 : (@F.expr_object_3_val_4 v3 v4 (@F.ret_2 .t_value v0 v6) v8).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v6 (Site.first (Site.rest (Site.rest (Site.inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3))))).mp (availableSlot ((readNode (k:="expr_object_3_val") (xs:=[v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val]) r267 marker267 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_object_3_val" [v3.val,v4.val,(@F.ret_2 .t_value v0 v6).val,v8.val] i3)))))
    have p2 : Post base (.expr v0 v2 (F.expr_object_4_4 v3 v4 v5 v8) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v2 (F.expr_object_4_4 v3 v4 v5 v8) v7) := ⟨z3, (.inl (neutral (k:="expr_object_4") (xs:=[v3.val,v4.val,(@F.descriptor_of_attributes_1 v5).val,v8.val]) r268 marker268))⟩
    have d2 : Return base (.expr v0 v2 (F.expr_object_4_4 v3 v4 v5 v8) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_create_new_function_in_3 v1 (F.nil_0) v2) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_create_new_function_in_3 v1 (F.nil_0) v2) v6) := ⟨origin.1, (.inl (neutral (k:="spec_create_new_function_in") (xs:=[v1.val,(@F.nil_0 .t_string).val,v2.val]) r677 marker677))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_create_new_function_in_3 v1 (F.nil_0) v2) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_object_3_get_4 v3 v4 v6 v7) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_object_3_get_4 v3 v4 v6 v7) v5) := ⟨origin.1, (.inl ((node (k:="expr_object_3_get") (xs:=[v3.val,v4.val,v6.val,v7.val]) r265 marker265 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_object_3_get_4 v3 v4 v6 v7) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 _g1 entry _result origin prior => by
    have i3 : (@F.expr_object_3_get_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (Site.first (Site.rest (Site.rest (Site.inputs "expr_object_3_get" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3))))).mp (availableSlot ((readNode (k:="expr_object_3_get") (xs:=[v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val]) r265 marker265 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_object_3_get" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3)))))
    have p2 : Post base (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8) := ⟨z3, (.inl (neutral (k:="expr_object_4") (xs:=[v4.val,v5.val,v3.val,v7.val]) r268 marker268))⟩
    have d2 : Return base (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_create_new_function_in_3 v1 v8 v7) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_create_new_function_in_3 v1 v8 v7) v6) := ⟨origin.1, (.inl (neutral (k:="spec_create_new_function_in") (xs:=[v1.val,v8.val,v7.val]) r677 marker677))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_create_new_function_in_3 v1 v8 v7) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_object_3_set_4 v2 v3 v6 v4) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_object_3_set_4 v2 v3 v6 v4) v5) := ⟨origin.1, (.inl ((node (k:="expr_object_3_set") (xs:=[v2.val,v3.val,v6.val,v4.val]) r266 marker266 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_object_3_set_4 v2 v3 v6 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 _g1 entry _result origin prior => by
    have i3 : (@F.expr_object_3_set_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (Site.first (Site.rest (Site.rest (Site.inputs "expr_object_3_set" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3))))).mp (availableSlot ((readNode (k:="expr_object_3_set") (xs:=[v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val]) r266 marker266 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_object_3_set" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val,v7.val] i3)))))
    have p2 : Post base (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8) := firstChild prior
    have h2 : Entry base (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8) := ⟨z3, (.inl (neutral (k:="expr_object_4") (xs:=[v4.val,v5.val,v3.val,v7.val]) r268 marker268))⟩
    have d2 : Return base (.expr v0 v2 (F.expr_object_4_4 v4 v5 v3 v7) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_4 v3 v4 v2 (F.false_0)) v7) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_4 v3 v4 v2 (F.false_0)) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v3.val,v4.val,v2.val,(@F.false_0).val]) r788 marker788))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_4 v3 v4 v2 (F.false_0)) v7) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_object_5_3 v3 v5 v7) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_object_5_3 v3 v5 v7) v6) := ⟨origin.1, (.inl ((node (k:="expr_object_5") (xs:=[v3.val,v5.val,v7.val]) r269 marker269 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_object_5_3 v3 v5 v7) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.expr_object_5_3 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.outState v0 (@F.res_normal_1 v3) (Site.first (Site.rest (Site.rest (Site.inputs "expr_object_5" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val] i3))))).mp (availableSlot ((readNode (k:="expr_object_5") (xs:=[v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val]) r269 marker269 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_object_5" [v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 v3)).val] i3)))))
    have p1 : Post base (.expr v0 v2 (F.expr_object_1_2 v4 v5) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.expr_object_1_2 v4 v5) v6) := ⟨z3, (.inl (neutral (k:="expr_object_1") (xs:=[v4.val,v5.val]) r263 marker263))⟩
    have d1 : Return base (.expr v0 v2 (F.expr_object_1_2 v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v1 v2 (F.expr_access_2 v3 (F.expr_literal_1 (F.literal_string_1 v0))) v4) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.expr_access_2 v3 (F.expr_literal_1 (F.literal_string_1 v0))) v4) := ⟨origin.1, (.inl (neutral (k:="expr_access") (xs:=[v3.val,(@F.expr_literal_1 (@F.literal_string_1 v0)).val]) r194 marker194))⟩
    have d1 : Return base (.expr v1 v2 (F.expr_access_2 v3 (F.expr_literal_1 (F.literal_string_1 v0))) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v2.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_access_1_2 v4 v3) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_access_1_2 v4 v3) v5) := ⟨origin.1, (.inl ((node (k:="expr_access_1") (xs:=[v4.val,v3.val]) r195 marker195 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_access_1_2 v4 v3) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.expr_access_1_2 (@F.ret_2 .t_value v1 v3) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] i3))).mp (availableSlot ((readNode (k:="expr_access_1") (xs:=[(@F.ret_2 .t_value v1 v3).val,v4.val]) r195 marker195 i3) origin.2).1 (Site.first (Site.inputs "expr_access_1" [(@F.ret_2 .t_value v1 v3).val,v4.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v4.val]) r724 marker724))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_expr_get_value_1 v4) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_access_2_2 v3 v5) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_access_2_2 v3 v5) v6) := ⟨z3, (.inl ((node (k:="expr_access_2") (xs:=[v3.val,v5.val]) r196 marker196 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_access_2_2 v3 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.expr_access_2_2 v3 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="expr_access_2") (xs:=[v3.val,(@F.ret_2 .t_value v1 v4).val]) r196 marker196 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_access_2" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_check_object_coercible_1 v3) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_check_object_coercible_1 v3) v5) := ⟨z3, (.inl (neutral (k:="spec_check_object_coercible") (xs:=[v3.val]) r657 marker657))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_check_object_coercible_1 v3) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_access_3_3 v3 v5 v4) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_access_3_3 v3 v5 v4) v6) := ⟨z3, (.inl ((node (k:="expr_access_3") (xs:=[v3.val,v5.val,v4.val]) r197 marker197 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_access_3_3 v3 v5 v4) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.expr_access_3_3 v3 (@F.out_void_1 v1) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outVoid v1 (Site.first (Site.rest (Site.inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] i3)))).mp (availableSlot ((readNode (k:="expr_access_3") (xs:=[v3.val,(@F.out_void_1 v1).val,v4.val]) r197 marker197 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_access_3" [v3.val,(@F.out_void_1 v1).val,v4.val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_to_string_1 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_to_string_1 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_string") (xs:=[v4.val]) r898 marker898))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_to_string_1 v4) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_access_4_2 v3 v5) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_access_4_2 v3 v5) v6) := ⟨z3, (.inl ((node (k:="expr_access_4") (xs:=[v3.val,v5.val]) r198 marker198 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_access_4_2 v3 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

theorem transferFamily07 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family07 cfg g xs) : Transfer base g xs :=
  Execution.Family07.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry result origin _prior => by
    have i3 : (@F.expr_access_4_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.rest (Site.inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="expr_access_4") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r198 marker198 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_access_4" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_ref_1 v5)) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v2.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_new_1_2 v4 v3) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_new_1_2 v4 v3) v5) := ⟨origin.1, (.inl ((node (k:="expr_new_1") (xs:=[v4.val,v3.val]) r259 marker259 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_new_1_2 v4 v3) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.expr_new_1_2 (@F.ret_2 .t_value v1 v4) v3).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] i3))).mp (availableSlot ((readNode (k:="expr_new_1") (xs:=[(@F.ret_2 .t_value v1 v4).val,v3.val]) r259 marker259 i3) origin.2).1 (Site.first (Site.inputs "expr_new_1" [(@F.ret_2 .t_value v1 v4).val,v3.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_list_expr_1 v3) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_list_expr_1 v3) v5) := ⟨z3, (.inl (neutral (k:="spec_list_expr") (xs:=[v3.val]) r769 marker769))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_list_expr_1 v3) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_new_2_2 v4 v5) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_new_2_2 v4 v5) v6) := ⟨z3, (.inl ((node (k:="expr_new_2") (xs:=[v4.val,v5.val]) r260 marker260 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_new_2_2 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 _g1 entry _result origin prior => by
    have i3 : (@F.expr_new_2_2 v4 (@F.ret_2 (.seq .t_value) v0 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v5 (Site.first (Site.rest (Site.inputs "expr_new_2" [v4.val,(@F.ret_2 (.seq .t_value) v0 v5).val] i3)))).mp (availableSlot ((readNode (k:="expr_new_2") (xs:=[v4.val,(@F.ret_2 (.seq .t_value) v0 v5).val]) r260 marker260 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_new_2" [v4.val,(@F.ret_2 (.seq .t_value) v0 v5).val] i3))))
    have p2 : Post base (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨z3, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 _g1 entry _result origin prior => by
    have i3 : (@F.expr_new_2_2 (@F.value_object_1 v4) (@F.ret_2 (.seq .t_value) v0 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v5 (Site.first (Site.rest (Site.inputs "expr_new_2" [(@F.value_object_1 v4).val,(@F.ret_2 (.seq .t_value) v0 v5).val] i3)))).mp (availableSlot ((readNode (k:="expr_new_2") (xs:=[(@F.value_object_1 v4).val,(@F.ret_2 (.seq .t_value) v0 v5).val]) r260 marker260 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_new_2" [(@F.value_object_1 v4).val,(@F.ret_2 (.seq .t_value) v0 v5).val] i3))))
    have p2 : Post base (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨z3, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.expr_new_2_2 (@F.value_object_1 v3) (@F.ret_2 (.seq .t_value) v0 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 v4 (Site.first (Site.rest (Site.inputs "expr_new_2" [(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val] i3)))).mp (availableSlot ((readNode (k:="expr_new_2") (xs:=[(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val]) r260 marker260 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_new_2" [(@F.value_object_1 v3).val,(@F.ret_2 (.seq .t_value) v0 v4).val] i3))))
    have p1 : Post base (.expr v0 v2 (F.spec_construct_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v2 (F.spec_construct_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_construct") (xs:=[v3.val,v4.val]) r658 marker658))⟩
    have d1 : Return base (.expr v0 v2 (F.spec_construct_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 v2 v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 v2 v4) := ⟨origin.1, (.inl (expression v2 p1.1.2.2))⟩
    have d1 : Return base (.expr v0 v1 v2 v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_call_1_3 v4 (F.is_syntactic_eval_1 v2) v3) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_call_1_3 v4 (F.is_syntactic_eval_1 v2) v3) v5) := ⟨origin.1, (.inl ((node (k:="expr_call_1") (xs:=[v4.val,(@F.is_syntactic_eval_1 v2).val,v3.val]) r233 marker233 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_call_1_3 v4 (F.is_syntactic_eval_1 v2) v3) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.expr_call_1_3 (@F.out_ter_2 v1 (@F.res_normal_1 v3)) v4 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3))).mp (availableSlot ((readNode (k:="expr_call_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val]) r233 marker233 i3) origin.2).1 (Site.first (Site.inputs "expr_call_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val,v4.val,v5.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_get_value_1 v3) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_get_value_1 v3) v6) := ⟨z3, (.inl (neutral (k:="spec_get_value") (xs:=[v3.val]) r762 marker762))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_get_value_1 v3) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_call_2_4 v3 v4 v5 v6) v7) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_call_2_4 v3 v4 v5 v6) v7) := ⟨z3, (.inl ((node (k:="expr_call_2") (xs:=[(@F.res_normal_1 v3).val,v4.val,v5.val,v6.val]) r234 marker234 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_call_2_4 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.expr_call_2_4 (@F.res_normal_1 v3) v6 v5 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3)))))).mp (availableSlot ((readNode (k:="expr_call_2") (xs:=[(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val]) r234 marker234 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_2" [(@F.res_normal_1 v3).val,v6.val,v5.val,(@F.ret_2 .t_value v1 v4).val] i3))))))
    have p1 : Post base (.spec v1 v2 (F.spec_list_expr_1 v5) v7) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_list_expr_1 v5) v7) := ⟨z3, (.inl (neutral (k:="spec_list_expr") (xs:=[v5.val]) r769 marker769))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_list_expr_1 v5) v7) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_call_3_4 v3 v4 v6 v7) v8) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_call_3_4 v3 v4 v6 v7) v8) := ⟨z3, (.inl ((node (k:="expr_call_3") (xs:=[(@F.res_normal_1 v3).val,v4.val,v6.val,v7.val]) r235 marker235 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_call_3_4 v3 v4 v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.expr_call_3_4 (@F.res_normal_1 v4) v5 v6 (@F.ret_2 (.seq .t_value) v1 v7)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v7 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_3" [(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val] i3)))))).mp (availableSlot ((readNode (k:="expr_call_3") (xs:=[(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val]) r235 marker235 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_3" [(@F.res_normal_1 v4).val,v5.val,v6.val,(@F.ret_2 (.seq .t_value) v1 v7).val] i3))))))
    have p2 : Post base (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨z3, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.expr_call_3_4 (@F.res_normal_1 v5) (@F.value_object_1 v0) v6 (@F.ret_2 (.seq .t_value) v2 v7)).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.returned v2 v7 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] i3)))))).mp (availableSlot ((readNode (k:="expr_call_3") (xs:=[(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val]) r235 marker235 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_3" [(@F.res_normal_1 v5).val,(@F.value_object_1 v0).val,v6.val,(@F.ret_2 (.seq .t_value) v2 v7).val] i3))))))
    have p2 : Post base (.expr v2 v3 (F.expr_call_4_4 v5 v0 v6 v7) v4) := firstChild prior
    have h2 : Entry base (.expr v2 v3 (F.expr_call_4_4 v5 v0 v6 v7) v4) := ⟨z3, (.inl (neutral (k:="expr_call_4") (xs:=[(@F.res_normal_1 v5).val,v0.val,v6.val,v7.val]) r236 marker236))⟩
    have d2 : Return base (.expr v2 v3 (F.expr_call_4_4 v5 v0 v6 v7) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 v7 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v1 v2 (F.expr_call_5_4 v5 v6 v7 (F.out_ter_2 v1 v0)) v3) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.expr_call_5_4 v5 v6 v7 (F.out_ter_2 v1 v0)) v3) := ⟨origin.1, (.inl ((node (k:="expr_call_5") (xs:=[v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v0))).val]) r237 marker237 p3.1.2.2).mpr ⟨fun _ => ((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v0)) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_5" [v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v0))).val] p3.1.2.2)))))).mpr origin.1), trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.expr_call_5_4 v5 v6 v7 (F.out_ter_2 v1 v0)) v3) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v2 v3 (F.spec_env_record_implicit_this_value_1 v0) v1) := firstChild prior
    have h2 : Entry base (.expr v2 v3 (F.spec_env_record_implicit_this_value_1 v0) v1) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_implicit_this_value") (xs:=[v0.val]) r708 marker708))⟩
    have d2 : Return base (.expr v2 v3 (F.spec_env_record_implicit_this_value_1 v0) v1) := p2.2.2 h2
    have p3 : Post base (.expr v2 v3 (F.expr_call_5_4 v6 v7 v8 v1) v4) := later prior
    have h3 : Entry base (.expr v2 v3 (F.expr_call_5_4 v6 v7 v8 v1) v4) := ⟨origin.1, (.inl ((node (k:="expr_call_5") (xs:=[v6.val,v7.val,v8.val,v1.val]) r237 marker237 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v2 v3 (F.expr_call_5_4 v6 v7 v8 v1) v4) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.expr_call_5_4 v3 v4 v5 (F.out_ter_2 v0 (F.undef_0))) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.expr_call_5_4 v3 v4 v5 (F.out_ter_2 v0 (F.undef_0))) v6) := ⟨origin.1, (.inl ((node (k:="expr_call_5") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val]) r237 marker237 p1.1.2.2).mpr ⟨fun _ => ((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] p1.1.2.2)))))).mpr origin.1), trivial⟩))⟩
    have d1 : Return base (.expr v0 v1 (F.expr_call_5_4 v3 v4 v5 (F.out_ter_2 v0 (F.undef_0))) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.expr_call_5_4 (show E .t_object_loc from (@F.prealloc_global_eval_0)) v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))).mp (availableSlot ((readNode (k:="expr_call_5") (xs:=[(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r237 marker237 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_5" [(show E .t_object_loc from (@F.prealloc_global_eval_0)).val,v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_global_eval_2 v3 v4) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_global_eval_2 v3 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_call_global_eval") (xs:=[v3.val,v4.val]) r598 marker598))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_global_eval_2 v3 v4) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.expr_call_5_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))).mp (availableSlot ((readNode (k:="expr_call_5") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val]) r237 marker237 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "expr_call_5" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))
    have p2 : Post base (.expr v1 v2 (F.spec_call_3 v3 v6 v5) v7) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_3 v3 v6 v5) v7) := ⟨z3, (.inl (neutral (k:="spec_call") (xs:=[v3.val,v6.val,v5.val]) r543 marker543))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_3 v3 v6 v5) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_creating_function_object_4 v2 v3 v4 (F.funcbody_is_strict_1 v3)) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_creating_function_object_4 v2 v3 v4 (F.funcbody_is_strict_1 v3)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_creating_function_object") (xs:=[v2.val,v3.val,v4.val,(@F.funcbody_is_strict_1 v3).val]) r678 marker678))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_creating_function_object_4 v2 v3 v4 (F.funcbody_is_strict_1 v3)) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 _v3 _v4 v5 v6 v7 v8 v9 v10 v11 g1 _g2 _g3 entry _result origin prior => by
    have i1 : v6.val.ok = true := entry.1
    have i2 : v7.val.ok = true := entry.2.1
    have z3 : Retains base v1.val := unpack v0 v1 (@F.lexical_env_alloc_decl_2 v6 (@F.execution_ctx_lexical_env_1 v7)) g1 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := stateNext v6 (Stored.stateFits v6 i1); exact (@total_lexical_env_alloc_decl_2 v6 (@F.execution_ctx_lexical_env_1 v7) i1 (by exact (@total_execution_ctx_lexical_env_1 v7 i2 (by rw [widthContext v7 (Stored.contextFits v7 i2)]; decide)).2) (by rw [widthState v6 (Stored.stateFits v6 i1)]; decide) w_0_0 w_0_1).2)) (Reach.declarative v6 (@F.execution_ctx_lexical_env_1 v7) origin.1)
    have p4 : Post base (.expr v1 v7 (F.spec_env_record_create_immutable_binding_2 v2 v8) v5) := firstChild prior
    have h4 : Entry base (.expr v1 v7 (F.spec_env_record_create_immutable_binding_2 v2 v8) v5) := ⟨z3, (.inl (neutral (k:="spec_env_record_create_immutable_binding") (xs:=[v2.val,v8.val]) r694 marker694))⟩
    have d4 : Return base (.expr v1 v7 (F.spec_env_record_create_immutable_binding_2 v2 v8) v5) := p4.2.2 h4
    have p5 : Post base (.expr v1 v7 (F.expr_function_1_6 v8 v9 v10 v2 v0 v5) v11) := later prior
    have h5 : Entry base (.expr v1 v7 (F.expr_function_1_6 v8 v9 v10 v2 v0 v5) v11) := ⟨z3, (.inl ((node (k:="expr_function_1") (xs:=[v8.val,v9.val,v10.val,v2.val,v0.val,v5.val]) r246 marker246 p5.1.2.2).mpr ⟨fun _ => d4, trivial⟩))⟩
    have d5 : Return base (.expr v1 v7 (F.expr_function_1_6 v8 v9 v10 v2 v0 v5) v11) := p5.2.2 h5
    exact ⟨d5, twoMore h4 h5⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.expr_function_1_6 v4 v5 v6 v7 v8 (@F.out_void_1 v2)).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outVoid v2 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3)))))))).mp (availableSlot ((readNode (k:="expr_function_1") (xs:=[v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val]) r246 marker246 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "expr_function_1" [v4.val,v5.val,v6.val,v7.val,v8.val,(@F.out_void_1 v2).val] i3))))))))
    have p1 : Post base (.expr v2 v3 (F.spec_creating_function_object_4 v5 v6 v8 (F.funcbody_is_strict_1 v6)) v0) := firstChild prior
    have h1 : Entry base (.expr v2 v3 (F.spec_creating_function_object_4 v5 v6 v8 (F.funcbody_is_strict_1 v6)) v0) := ⟨z3, (.inl (neutral (k:="spec_creating_function_object") (xs:=[v5.val,v6.val,v8.val,(@F.funcbody_is_strict_1 v6).val]) r678 marker678))⟩
    have d1 : Return base (.expr v2 v3 (F.spec_creating_function_object_4 v5 v6 v8 (F.funcbody_is_strict_1 v6)) v0) := p1.2.2 h1
    have p2 : Post base (.expr v2 v3 (F.expr_function_2_3 v4 v7 v0) v9) := later prior
    have h2 : Entry base (.expr v2 v3 (F.expr_function_2_3 v4 v7 v0) v9) := ⟨z3, (.inl ((node (k:="expr_function_2") (xs:=[v4.val,v7.val,v0.val]) r247 marker247 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v2 v3 (F.expr_function_2_3 v4 v7 v0) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.expr_function_2_3 v4 v5 (@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))))).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.outState v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6))) (Site.first (Site.rest (Site.rest (Site.inputs "expr_function_2" [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] i3))))).mp (availableSlot ((readNode (k:="expr_function_2") (xs:=[v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val]) r247 marker247 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_function_2" [v4.val,v5.val,(@F.out_ter_2 v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v6)))).val] i3)))))
    have p1 : Post base (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v5 v4 v6) v0) := firstChild prior
    have h1 : Entry base (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v5 v4 v6) v0) := ⟨z3, (.inl (neutral (k:="spec_env_record_initialize_immutable_binding") (xs:=[v5.val,v4.val,(@F.value_object_1 v6).val]) r710 marker710))⟩
    have d1 : Return base (.expr v2 v3 (F.spec_env_record_initialize_immutable_binding_3 v5 v4 v6) v0) := p1.2.2 h1
    have p2 : Post base (.expr v2 v3 (F.expr_function_3_2 v6 v0) v7) := later prior
    have h2 : Entry base (.expr v2 v3 (F.expr_function_3_2 v6 v0) v7) := ⟨z3, (.inl ((node (k:="expr_function_3") (xs:=[v6.val,v0.val]) r248 marker248 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v2 v3 (F.expr_function_3_2 v6 v0) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.expr_function_3_2 v3 (@F.out_void_1 v1)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outVoid v1 (Site.first (Site.rest (Site.inputs "expr_function_3" [v3.val,(@F.out_void_1 v1).val] i3)))).mp (availableSlot ((readNode (k:="expr_function_3") (xs:=[v3.val,(@F.out_void_1 v1).val]) r248 marker248 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_function_3" [v3.val,(@F.out_void_1 v1).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 v3 v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 v3 v4) := ⟨origin.1, (.inl (expression v3 p2.1.2.2))⟩
    have d2 : Return base (.expr v0 v1 v3 v4) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.expr_prepost_1_2 v2 v4) v5) := later prior
    have h3 : Entry base (.expr v0 v1 (F.expr_prepost_1_2 v2 v4) v5) := ⟨origin.1, (.inl ((node (k:="expr_prepost_1") (xs:=[v2.val,v4.val]) r270 marker270 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.expr_prepost_1_2 v2 v4) v5) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.expr_prepost_1_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.rest (Site.inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))).mp (availableSlot ((readNode (k:="expr_prepost_1") (xs:=[v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r270 marker270 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_prepost_1" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))
    have p1 : Post base (.spec v1 v2 (F.spec_get_value_1 v3) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_get_value_1 v3) v5) := ⟨z3, (.inl (neutral (k:="spec_get_value") (xs:=[v3.val]) r762 marker762))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_get_value_1 v3) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_prepost_2_3 v4 v3 v5) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_prepost_2_3 v4 v3 v5) v6) := ⟨z3, (.inl ((node (k:="expr_prepost_2") (xs:=[v4.val,(@F.res_normal_1 v3).val,v5.val]) r271 marker271 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_prepost_2_3 v4 v3 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.expr_prepost_2_3 v4 (@F.res_normal_1 v3) (@F.ret_2 .t_value v1 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] i3))))).mp (availableSlot ((readNode (k:="expr_prepost_2") (xs:=[v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val]) r271 marker271 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_prepost_2" [v4.val,(@F.res_normal_1 v3).val,(@F.ret_2 .t_value v1 v5).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_to_number_1 v5) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_to_number_1 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_to_number") (xs:=[v5.val]) r891 marker891))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_to_number_1 v5) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_prepost_3_3 v4 v3 v6) v7) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_prepost_3_3 v4 v3 v6) v7) := ⟨z3, (.inl ((node (k:="expr_prepost_3") (xs:=[v4.val,(@F.res_normal_1 v3).val,v6.val]) r272 marker272 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_prepost_3_3 v4 v3 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

end JsProof.JSCert.Typed.Reach
