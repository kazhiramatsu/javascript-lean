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

theorem transferFamily32 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family32 cfg g xs) : Transfer base g xs :=
  Execution.Family32.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_3_3 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_array_proto_pop_3_nonempty_3") (xs:=[v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r574 marker574 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_pop_3_nonempty_3" [v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_delete_1_4 (F.builtin_delete_default_0) v3 v4 (F.throw_true_0)) v7) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_delete_1_4 (F.builtin_delete_default_0) v3 v4 (F.throw_true_0)) v7) := ⟨z3, (.inl (neutral (k:="spec_object_delete_1") (xs:=[(@F.builtin_delete_default_0).val,v3.val,v4.val,(@F.throw_true_0).val]) r826 marker826))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_delete_1_4 (F.builtin_delete_default_0) v3 v4 (F.throw_true_0)) v7) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 v7) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 v7) v6) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_pop_3_nonempty_4") (xs:=[v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val,v5.val,v7.val]) r575 marker575 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 v7) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_4_4 v3 v4 v5 (@F.out_ter_2 v1 v8)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v8 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] i3)))))).mp (availableSlot ((readNode (k:="spec_call_array_proto_pop_3_nonempty_4") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val]) r575 marker575 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_pop_3_nonempty_4" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 v8).val] i3))))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_true_0)) v7) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_true_0)) v7) := ⟨z3, (.inl (neutral (k:="spec_object_put") (xs:=[v3.val,(@F.lit27).val,v4.val,(@F.throw_true_0).val]) r844 marker844))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_put_4 v3 (F.lit27) v4 (F.throw_true_0)) v7) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_5_2 v5 v7) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_5_2 v5 v7) v6) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_pop_3_nonempty_5") (xs:=[v5.val,v7.val]) r576 marker576 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_pop_3_nonempty_5_2 v5 v7) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _gextra1 entry result origin _prior => by
    have i3 : (@F.spec_call_array_proto_pop_3_nonempty_5_2 v3 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v4 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_pop_3_nonempty_5" [v3.val,(@F.out_ter_2 v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_pop_3_nonempty_5") (xs:=[v3.val,(@F.out_ter_2 v1 v4).val]) r576 marker576 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_pop_3_nonempty_5" [v3.val,(@F.out_ter_2 v1 v4).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_object_1 v2) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_object_1 v2) v5) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v2.val]) r894 marker894))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_object_1 v2) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_proto_push_1_2 v5 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_proto_push_1_2 v5 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_push_1") (xs:=[v5.val,v3.val]) r577 marker577 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_proto_push_1_2 v5 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_push_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "spec_call_array_proto_push_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_call_array_proto_push_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r577 marker577 i3) origin.2).1 (Site.first (Site.inputs "spec_call_array_proto_push_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v6) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,(@F.lit27).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit27)) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_push_2_3 v3 v4 v6) v5) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_push_2_3 v3 v4 v6) v5) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_push_2") (xs:=[v3.val,v4.val,v6.val]) r578 marker578 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_push_2_3 v3 v4 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_push_2_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_array_proto_push_2") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r578 marker578 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_push_2" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))
    have p1 : Post base (.spec v1 v2 (F.spec_to_uint32_1 v5) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_uint32_1 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_to_uint32") (xs:=[v5.val]) r901 marker901))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_uint32_1 v5) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_push_3_3 v3 v4 v6) v7) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_push_3_3 v3 v4 v6) v7) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_push_3") (xs:=[v3.val,v4.val,v6.val]) r579 marker579 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_push_3_3 v3 v4 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_push_3_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_array_proto_push_3") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val]) r579 marker579 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_push_3" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v4 v5) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v4 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_call_array_proto_push_4") (xs:=[v3.val,v4.val,v5.val]) r580 marker580))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_call_array_proto_push_5_2 v2 (F.JsNumber_of_int_1 v3)) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_call_array_proto_push_5_2 v2 (F.JsNumber_of_int_1 v3)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_array_proto_push_5") (xs:=[v2.val,(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v3))).val]) r584 marker584))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_call_array_proto_push_5_2 v2 (F.JsNumber_of_int_1 v3)) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3) v6) := ⟨origin.1, (.inl (neutral (k:="spec_call_array_proto_push_4_nonempty_1") (xs:=[v2.val,v4.val,v5.val,v3.val]) r581 marker581))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_1_4 v2 v4 v5 v3) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v7) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v7) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5))).val]) r898 marker898))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v7) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_2_5 v2 v4 v5 v3 v7) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_2_5 v2 v4 v5 v3 v7) v6) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_push_4_nonempty_2") (xs:=[v2.val,v4.val,v5.val,v3.val,v7.val]) r582 marker582 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_proto_push_4_nonempty_2_5 v2 v4 v5 v3 v7) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_push_4_nonempty_2_5 v3 v6 v7 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))).mp (availableSlot ((readNode (k:="spec_call_array_proto_push_4_nonempty_2") (xs:=[v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r582 marker582 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_push_4_nonempty_2" [v3.val,v6.val,v7.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_put_4 v3 v4 v5 (F.throw_true_0)) v9) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_put_4 v3 v4 v5 (F.throw_true_0)) v9) := ⟨z3, (.inl (neutral (k:="spec_object_put") (xs:=[v3.val,v4.val,v5.val,(@F.throw_true_0).val]) r844 marker844))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_put_4 v3 v4 v5 (F.throw_true_0)) v9) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_array_proto_push_4_nonempty_3_5 v3 v6 v7 v5 v9) v8) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_array_proto_push_4_nonempty_3_5 v3 v6 v7 v5 v9) v8) := ⟨z3, (.inl ((node (k:="spec_call_array_proto_push_4_nonempty_3") (xs:=[v3.val,v6.val,v7.val,v5.val,v9.val]) r583 marker583 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_array_proto_push_4_nonempty_3_5 v3 v6 v7 v5 v9) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _gextra1 entry _result origin prior => by
    have i3 : (@F.spec_call_array_proto_push_4_nonempty_3_5 v3 v5 v6 v4 (@F.out_ter_2 v1 v8)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v8 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] i3))))))).mp (availableSlot ((readNode (k:="spec_call_array_proto_push_4_nonempty_3") (xs:=[v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val]) r583 marker583 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_array_proto_push_4_nonempty_3" [v3.val,v5.val,v6.val,v4.val,(@F.out_ter_2 v1 v8).val] i3)))))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v5 (F.sym40 v6 (F.sym45))) v7) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v5 (F.sym40 v6 (F.sym45))) v7) := ⟨z3, (.inl (neutral (k:="spec_call_array_proto_push_4") (xs:=[v3.val,v5.val,(@F.sym40 v6 (@F.sym45)).val]) r580 marker580))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_array_proto_push_4_3 v3 v5 (F.sym40 v6 (F.sym45))) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) v3 (F.throw_true_0)) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) v3 (F.throw_true_0)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_put") (xs:=[v2.val,(@F.lit27).val,v3.val,(@F.throw_true_0).val]) r844 marker844))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_put_4 v2 (F.lit27) v3 (F.throw_true_0)) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_array_proto_push_6_2 v3 v5) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_array_proto_push_6_2 v3 v5) v4) := ⟨origin.1, (.inl ((node (k:="spec_call_array_proto_push_6") (xs:=[v3.val,v5.val]) r585 marker585 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_array_proto_push_6_2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _gextra1 entry result origin _prior => by
    have i3 : (@F.spec_call_array_proto_push_6_2 v3 (@F.out_ter_2 v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 v4 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_push_6" [v3.val,(@F.out_ter_2 v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_array_proto_push_6") (xs:=[v3.val,(@F.out_ter_2 v1 v4).val]) r585 marker585 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_array_proto_push_6" [v3.val,(@F.out_ter_2 v1 v4).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr z3), noMore⟩)
  (fun v0 v1 _v2 v3 v4 v5 _v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_to_string_1 v5) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_string_1 v5) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[v5.val]) r898 marker898))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_string_1 v5) v4) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_call_string_non_empty_1 v4) v3) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_call_string_non_empty_1 v4) v3) := ⟨origin.1, (.inl ((node (k:="spec_call_string_non_empty") (xs:=[v4.val]) r656 marker656 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_call_string_non_empty_1 v4) v3) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_call_string_non_empty_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))) (Site.first (Site.inputs "spec_call_string_non_empty" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))).val] i3))).mp (availableSlot ((readNode (k:="spec_call_string_non_empty") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))).val]) r656 marker656 i3) origin.2).1 (Site.first (Site.inputs "spec_call_string_non_empty" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3))))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v3)))) result).mpr z3), noMore⟩)
  (fun v0 _v1 _v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 _v3 v4 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_construct_string_1_1 v2) v4) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_construct_string_1_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_construct_string_1") (xs:=[v2.val]) r667 marker667))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_construct_string_1_1 v2) v4) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_construct_string_2_1 (F.out_ter_2 v0 (F.lit1))) v2) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_construct_string_2_1 (F.out_ter_2 v0 (F.lit1))) v2) := ⟨origin.1, (.inl ((node (k:="spec_construct_string_2") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val]) r668 marker668 p1.1.2.2).mpr ⟨fun _ => ((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) (Site.first (Site.inputs "spec_construct_string_2" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val] p1.1.2.2))).mpr origin.1), trivial⟩))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_construct_string_2_1 (F.out_ter_2 v0 (F.lit1))) v2) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_string_1 v2) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_string_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[v2.val]) r898 marker898))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_string_1 v2) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_construct_string_2_1 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_construct_string_2_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_construct_string_2") (xs:=[v3.val]) r668 marker668 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_construct_string_2_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 _v4 v5 v6 v7 _g1 g2 _g3 _g4 _g5 g6 g7 _gextra1 entry result origin _prior => by
    have i3 : (@F.spec_construct_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) (Site.first (Site.inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))).mp (availableSlot ((readNode (k:="spec_construct_string_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val]) r668 marker668 i3) origin.2).1 (Site.first (Site.inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3)))
    have z4 : Retains base v2.val := unpack v5 v2 (@F.object_alloc_2 v1 v7) g6 (transfer g6 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v1 (Stored.stateFits v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3))))); exact (@total_object_alloc_2 v1 v7 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))).val] (first (inputs "spec_construct_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val] i3)))) (first (inputs "object_class_" [v7.val] (transfer g2 (@total_lit13).2))) w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v1 v7 z3)
    have z5 : Retains base v3.val := Reach.write v2 v5 (@F.lit27) (@F.attributes_data_of_1 (@F.attributes_data_intro_constant_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.String_length_1 v6)))))) v3 g7 z4
    exact ⟨((Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) result).mpr z5), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_proto_value_of_0) v2 v3) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_proto_value_of_0) v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_prealloc") (xs:=[(@F.prealloc_string_proto_value_of_0).val,v2.val,v3.val]) r655 marker655))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_call_prealloc_3 (F.prealloc_string_proto_value_of_0) v2 v3) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 _v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v2)) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 _v2 v3 _v4 _g1 _g2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr origin.1), noMore⟩)
  step

theorem transferFamily33 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family33 cfg g xs) : Transfer base g xs :=
  Execution.Family33.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 _v4 _v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_to_boolean_1 v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_boolean_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_boolean") (xs:=[v2.val]) r864 marker864))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_boolean_1 v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_to_boolean_1 v2) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_boolean_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_boolean") (xs:=[v2.val]) r864 marker864))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_boolean_1 v2) v4) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_construct_bool_1_1 v4) v3) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_construct_bool_1_1 v4) v3) := ⟨origin.1, (.inl ((node (k:="spec_construct_bool_1") (xs:=[v4.val]) r661 marker661 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_construct_bool_1_1 v4) v3) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 _v5 _v6 g1 entry result origin _prior => by
    have i3 : (@F.spec_construct_bool_1_1 (@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))))).val.ok = true := entry.2.2
    have z3 : Retains base v4.val := (Reach.outState v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))) (Site.first (Site.inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))).mp (availableSlot ((readNode (k:="spec_construct_bool_1") (xs:=[(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val]) r661 marker661 i3) origin.2).1 (Site.first (Site.inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3)))
    have z4 : Retains base v3.val := unpack v1 v3 (@F.object_alloc_2 v4 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)))) g1 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v4 (Stored.stateFits v4 (first (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))); exact (@total_object_alloc_2 v4 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) (first (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3)))) (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2).2 (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_bool_1 v2)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))).val] (first (rest (inputs "out_ter" [v4.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2)))).val] (first (inputs "spec_construct_bool_1" [(@F.out_ter_2 v4 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v2))))).val] i3))))))))) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0)) (@total_prealloc_bool_proto_0).2).2 (@total_lit8).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v4 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_bool_proto_0))) (@F.lit8)) (@F.value_prim_1 (@F.prim_bool_1 v2))) z3)
    exact ⟨((Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v1))) result).mpr z4), noMore⟩)
  (fun v0 _v1 _v2 _v3 v4 _v6 _g1 _g2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 v4 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 _v4 _v5 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_number") (xs:=[v2.val]) r891 marker891))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_construct_number_1_1 (F.out_ter_2 v0 (F.JsNumber_zero_0))) v2) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_construct_number_1_1 (F.out_ter_2 v0 (F.JsNumber_zero_0))) v2) := ⟨origin.1, (.inl ((node (k:="spec_construct_number_1") (xs:=[(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))))).val]) r665 marker665 p1.1.2.2).mpr ⟨fun _ => ((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0))))) (Site.first (Site.inputs "spec_construct_number_1" [(@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_zero_0)))))).val] p1.1.2.2))).mpr origin.1), trivial⟩))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_construct_number_1_1 (F.out_ter_2 v0 (F.JsNumber_zero_0))) v2) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _v5 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_to_number_1 v2) v4) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_to_number_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_number") (xs:=[v2.val]) r891 marker891))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_to_number_1 v2) v4) := p3.2.2 h3
    have p4 : Post base (.expr v0 v1 (F.spec_construct_number_1_1 v4) v3) := later prior
    have h4 : Entry base (.expr v0 v1 (F.spec_construct_number_1_1 v4) v3) := ⟨origin.1, (.inl ((node (k:="spec_construct_number_1") (xs:=[v4.val]) r665 marker665 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v0 v1 (F.spec_construct_number_1_1 v4) v3) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 _v2 v3 _v4 v5 v6 g1 entry result origin _prior => by
    have i3 : (@F.spec_construct_number_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) (Site.first (Site.inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))).mp (availableSlot ((readNode (k:="spec_construct_number_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val]) r665 marker665 i3) origin.2).1 (Site.first (Site.inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3)))
    have z4 : Retains base v3.val := unpack v5 v3 (@F.object_alloc_2 v1 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6)))) g1 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v1 (Stored.stateFits v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))); exact (@total_object_alloc_2 v1 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3)))) (@total_object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6)) (@total_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2).2 (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_number_1 v6)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))).val] (first (inputs "spec_construct_number_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6))))).val] i3))))))))) (freshObject (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0)) (@total_prealloc_number_proto_0).2).2 (@total_lit11).2)).2 w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v1 (@F.object_with_primitive_value_2 (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_number_proto_0))) (@F.lit11)) (@F.value_prim_1 (@F.prim_number_1 v6))) z3)
    exact ⟨((Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) result).mpr z4), noMore⟩)
  (fun v0 _v1 _v2 _v3 v4 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v2) (F.undef_0)) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v2) (F.undef_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_build_error") (xs:=[(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v2))).val,(@F.value_prim_1 (@F.undef_0)).val]) r540 marker540))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v2) (F.undef_0)) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_error_1_1 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_error_1") (xs:=[v3.val]) r719 marker719 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_error_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "spec_error_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3))).mp (availableSlot ((readNode (k:="spec_error_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val]) r719 marker719 i3) origin.2).1 (Site.first (Site.inputs "spec_error_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_throw_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 _v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_error_1 v2) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_error_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[v2.val]) r718 marker718))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_error_1 v2) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 v3 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_error_1 v2) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_error_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[v2.val]) r718 marker718))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_error_1 v2) v3) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 _entry result origin _prior => by
    exact ⟨((Reach.outVoid v0 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 entry _result origin prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_build_error_2 v3 v4).val.ok = true := entry.2.2
    have z3 : Retains base v6.val := unpack v5 v6 (@F.object_alloc_2 v0 v2) g2 (transfer g2 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v2 i1 (transfer g1 (@total_object_new_2 v3 (@F.lit9) (first (inputs "spec_build_error" [v3.val,v4.val] i3)) (@total_lit9).2).2) w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v0 v2 origin.1)
    have p3 : Post base (.expr v6 v1 (F.spec_build_error_1_2 v5 v4) v7) := firstChild prior
    have h3 : Entry base (.expr v6 v1 (F.spec_build_error_1_2 v5 v4) v7) := ⟨z3, (.inl (neutral (k:="spec_build_error_1") (xs:=[v5.val,v4.val]) r541 marker541))⟩
    have d3 : Return base (.expr v6 v1 (F.spec_build_error_1_2 v5 v4) v7) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 _v1 v2 _v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) result).mpr origin.1), noMore⟩)
  step

end JsProof.JSCert.Typed.Reach
