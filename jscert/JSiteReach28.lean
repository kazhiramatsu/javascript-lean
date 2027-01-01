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

theorem transferFamily28 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family28 cfg g xs) : Transfer base g xs :=
  Execution.Family28.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_call_object_proto_is_prototype_of_2_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (Site.first (Site.inputs "spec_call_object_proto_is_prototype_of_2_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_proto_is_prototype_of_2_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val]) r642 marker642 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_proto_is_prototype_of_2_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_call_object_proto_is_prototype_of_2_3_2 v4 v3) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_object_proto_is_prototype_of_2_3_2 v4 v3) v5) := ⟨z3, (.inl (neutral (k:="spec_call_object_proto_is_prototype_of_2_3") (xs:=[v4.val,v3.val]) r643 marker643))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_object_proto_is_prototype_of_2_3_2 v4 v3) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_4_2 v3 v4) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_4_2 v3 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_proto_is_prototype_of_2_4") (xs:=[v3.val,v4.val]) r644 marker644))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_4_2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 _v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_3_2 v2 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_3_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_proto_is_prototype_of_2_3") (xs:=[v2.val,v3.val]) r643 marker643))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_3_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v4) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v4) v3) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_proto_prop_is_enumerable_1") (xs:=[v2.val,v4.val]) r645 marker645))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v4) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_string_1 v2) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_string_1 v2) v5) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[v2.val]) r898 marker898))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_string_1 v2) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_2_2 v3 v5) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_2_2 v3 v5) v4) := ⟨origin.1, (.inl ((node (k:="spec_call_object_proto_prop_is_enumerable_2") (xs:=[v3.val,v5.val]) r646 marker646 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_2_2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.rest (Site.inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_object_proto_prop_is_enumerable_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r646 marker646 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_to_object_1 v3) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_to_object_1 v3) v6) := ⟨z3, (.inl (neutral (k:="spec_to_object") (xs:=[v3.val]) r894 marker894))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_to_object_1 v3) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_3_2 v6 v4) v5) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_3_2 v6 v4) v5) := ⟨z3, (.inl ((node (k:="spec_call_object_proto_prop_is_enumerable_3") (xs:=[v6.val,v4.val]) r647 marker647 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_3_2 v6 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "spec_call_object_proto_prop_is_enumerable_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_proto_prop_is_enumerable_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r647 marker647 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_proto_prop_is_enumerable_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v3.val,v4.val]) r832 marker832))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_4_1 v6) v5) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_4_1 v6) v5) := ⟨z3, (.inl ((node (k:="spec_call_object_proto_prop_is_enumerable_4") (xs:=[v6.val]) r648 marker648 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_4_1 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 _v2 entry result origin _prior => by
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.descriptor v0 (@F.full_descriptor_undef_0) (Site.first (Site.inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_undef_0)).val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_proto_prop_is_enumerable_4") (xs:=[(@F.dret_2 v0 (@F.full_descriptor_undef_0)).val]) r648 marker648 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_undef_0)).val] i3)))
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr z3), noMore⟩)
  (fun v0 _v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.descriptor v0 (@F.full_descriptor_some_1 v3) (Site.first (Site.inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_proto_prop_is_enumerable_4") (xs:=[(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val]) r648 marker648 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] i3)))
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) result).mpr z3), noMore⟩)
  (fun v0 _v1 _v2 _v3 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_get_1_4 (F.builtin_get_default_0) v2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_get_1_4 (F.builtin_get_default_0) v2 v3 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_1") (xs:=[(@F.builtin_get_default_0).val,v2.val,v3.val,v4.val]) r829 marker829))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_get_1_4 (F.builtin_get_default_0) v2 v3 v4) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_function_get_1_3 v3 v4 v5) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_function_get_1_3 v3 v4 v5) v6) := ⟨origin.1, (.inl ((node (k:="spec_function_get_1") (xs:=[v3.val,v4.val,v5.val]) r736 marker736 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_function_get_1_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_function_get_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (Site.first (Site.rest (Site.rest (Site.inputs "spec_function_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))).mp (availableSlot ((readNode (k:="spec_function_get_1") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r736 marker736 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_function_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v6) := ⟨z3, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry result origin _prior => by
    have i3 : (@F.spec_function_get_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (Site.first (Site.rest (Site.rest (Site.inputs "spec_function_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))).mp (availableSlot ((readNode (k:="spec_function_get_1") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r736 marker736 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_function_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 _v3 _v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 _v4 _v5 v6 v7 _g1 _g2 _g3 _entry _result origin prior => by
    have p4 : Post base (.expr v0 v1 (F.spec_call_3 v3 v6 v7) v2) := firstChild prior
    have h4 : Entry base (.expr v0 v1 (F.spec_call_3 v3 v6 v7) v2) := ⟨origin.1, (.inl (neutral (k:="spec_call") (xs:=[v3.val,v6.val,v7.val]) r543 marker543))⟩
    have d4 : Return base (.expr v0 v1 (F.spec_call_3 v3 v6 v7) v2) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  (fun v0 _v1 _v2 _v3 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit30)) v0) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit30)) v0) := ⟨origin.1, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,(@F.lit30).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit30)) v0) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_function_has_instance_1_2 v4 v0) v5) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_function_has_instance_1_2 v4 v0) v5) := ⟨origin.1, (.inl ((node (k:="spec_function_has_instance_1") (xs:=[v4.val,v0.val]) r738 marker738 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_function_has_instance_1_2 v4 v0) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _g1 entry _result origin prior => by
    have i3 : (@F.spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_function_has_instance_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r738 marker738 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))
    have p2 : Post base (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v5) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v5) := ⟨z3, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (Site.first (Site.rest (Site.inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3)))).mp (availableSlot ((readNode (k:="spec_function_has_instance_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val]) r738 marker738 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_function_has_instance_2_2 v4 v3) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_function_has_instance_2_2 v4 v3) v5) := ⟨z3, (.inl (neutral (k:="spec_function_has_instance_2") (xs:=[v4.val,v3.val]) r739 marker739))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_function_has_instance_2_2 v4 v3) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 _v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_function_has_instance_3_2 v2 v4) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_function_has_instance_3_2 v2 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_function_has_instance_3") (xs:=[v2.val,v4.val]) r740 marker740))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_function_has_instance_3_2 v2 v4) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 _v2 _v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr origin.1), noMore⟩)
  step

theorem transferFamily29 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family29 cfg g xs) : Transfer base g xs :=
  Execution.Family29.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_function_has_instance_2_2 v2 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_function_has_instance_2_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_function_has_instance_2") (xs:=[v2.val,v3.val]) r739 marker739))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_function_has_instance_2_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 _v5 v6 v7 _g1 _g2 _g3 _entry _result origin prior => by
    have p4 : Post base (.expr v0 v1 (F.spec_function_proto_apply_3 v4 v6 v7) v3) := firstChild prior
    have h4 : Entry base (.expr v0 v1 (F.spec_function_proto_apply_3 v4 v6 v7) v3) := ⟨origin.1, (.inl (neutral (k:="spec_function_proto_apply") (xs:=[v4.val,v6.val,v7.val]) r743 marker743))⟩
    have d4 : Return base (.expr v0 v1 (F.spec_function_proto_apply_3 v4 v6 v7) v3) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  (fun v0 v1 v2 v3 _v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_3 v2 v3 (F.nil_0)) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_3 v2 v3 (F.nil_0)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call") (xs:=[v2.val,v3.val,(@F.nil_0 .t_value).val]) r543 marker543))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_3 v2 v3 (F.nil_0)) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 _v4 v6 _gextra1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v6) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_get_2 v5 (F.lit27)) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_get_2 v5 (F.lit27)) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_get") (xs:=[v5.val,(@F.lit27).val]) r828 marker828))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_get_2 v5 (F.lit27)) v6) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_function_proto_apply_1_4 v2 v3 v5 v6) v7) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_function_proto_apply_1_4 v2 v3 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="spec_function_proto_apply_1") (xs:=[v2.val,v3.val,v5.val,v6.val]) r744 marker744 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_function_proto_apply_1_4 v2 v3 v5 v6) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_function_proto_apply_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))).mp (availableSlot ((readNode (k:="spec_function_proto_apply_1") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val]) r744 marker744 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))
    have p1 : Post base (.spec v1 v2 (F.spec_to_uint32_1 v6) v7) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_uint32_1 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_to_uint32") (xs:=[v6.val]) r901 marker901))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_uint32_1 v6) v7) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_function_proto_apply_2_4 v3 v4 v5 v7) v8) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_function_proto_apply_2_4 v3 v4 v5 v7) v8) := ⟨z3, (.inl ((node (k:="spec_function_proto_apply_2") (xs:=[v3.val,v4.val,v5.val,v7.val]) r745 marker745 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_function_proto_apply_2_4 v3 v4 v5 v7) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_function_proto_apply_2_4 v3 v4 v5 (@F.ret_2 .t_int v1 v6)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v6 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] i3)))))).mp (availableSlot ((readNode (k:="spec_function_proto_apply_2") (xs:=[v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val]) r745 marker745 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] i3))))))
    have p1 : Post base (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v5 (F.sym44) v6) v7) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v5 (F.sym44) v6) v7) := ⟨z3, (.inl (neutral (k:="spec_function_proto_apply_get_args") (xs:=[v5.val,(@F.sym44).val,v6.val]) r747 marker747))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v5 (F.sym44) v6) v7) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_function_proto_apply_3_3 v3 v4 v7) v8) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_function_proto_apply_3_3 v3 v4 v7) v8) := ⟨z3, (.inl ((node (k:="spec_function_proto_apply_3") (xs:=[v3.val,v4.val,v7.val]) r746 marker746 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_function_proto_apply_3_3 v3 v4 v7) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_function_proto_apply_3_3 v3 v4 (@F.ret_2 (.seq .t_value) v1 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] i3))))).mp (availableSlot ((readNode (k:="spec_function_proto_apply_3") (xs:=[v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val]) r746 marker746 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_3 v3 v4 v5) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_3 v3 v4 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_call") (xs:=[v3.val,v4.val,v5.val]) r543 marker543))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_3 v3 v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 v3 _v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 _v7 _g1 _g2 _g3 _entry _result origin prior => by
    have p4 : Post base (.expr v0 v1 (F.spec_function_proto_bind_1_3 v3 v4 v5) v6) := firstChild prior
    have h4 : Entry base (.expr v0 v1 (F.spec_function_proto_bind_1_3 v3 v4 v5) v6) := ⟨origin.1, (.inl (neutral (k:="spec_function_proto_bind_1") (xs:=[v3.val,v4.val,v5.val]) r751 marker751))⟩
    have d4 : Return base (.expr v0 v1 (F.spec_function_proto_bind_1_3 v3 v4 v5) v6) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 g1 g2 g3 g4 g5 g6 g7 g8 entry _result origin prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_function_proto_bind_1_3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := unpack v3 v1 (@F.object_alloc_2 v0 v13) g8 (transfer g8 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v13 i1 (transfer g7 (SiteModel.Rep.clean (extensibleRep v12 (@F.true_0) (transferRep g6 (invokableRep v11 (@F.Some_1 .t_construct (@F.construct_after_bind_0)) (@F.Some_1 .t_call (@F.call_after_bind_0)) (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0)) (transferRep g5 (prototypeRep v10 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0))) (transferRep g4 (classRep v9 (@F.lit10) (transferRep g3 (detailsRep v8 (@F.None_0 (.seq .t_env_loc)) (@F.None_0 (.seq .t_string)) (@F.None_0 .t_funcbody) (@F.Some_1 .t_object_loc v4) (@F.Some_1 .t_value v5) (@F.Some_1 (.seq .t_value) v6) (@F.None_0 .t_object_loc) (transferRep g2 (getRep v7 (@F.builtin_get_function_0) (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2 (@total_lit12).2)) (@total_builtin_get_function_0).2)) (@total_None_0 (.seq .t_env_loc)).2 (@total_None_0 (.seq .t_string)).2 (@total_None_0 .t_funcbody).2 (@total_Some_1 .t_object_loc v4 (Witness.total v4 rfl)).2 (@total_Some_1 .t_value v5 (first (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3)))).2 (@total_Some_1 (.seq .t_value) v6 (first (rest (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3))))).2 (@total_None_0 .t_object_loc).2)) (@total_lit10).2)) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0)) (@total_prealloc_function_proto_0).2).2)) (@total_Some_1 .t_construct (@F.construct_after_bind_0) (@total_construct_after_bind_0).2).2 (@total_Some_1 .t_call (@F.call_after_bind_0) (@total_call_after_bind_0).2).2 (@total_Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0) (@total_builtin_has_instance_after_bind_0).2).2)) (@total_true_0).2))) w_0_0 w_0_1 w_0_2 w_0_3).2)) (Reach.alloc v0 v13 origin.1)
    have p9 : Post base (.expr v1 v2 (F.spec_function_proto_bind_2_3 v3 v4 v6) v14) := firstChild prior
    have h9 : Entry base (.expr v1 v2 (F.spec_function_proto_bind_2_3 v3 v4 v6) v14) := ⟨z3, (.inl (neutral (k:="spec_function_proto_bind_2") (xs:=[v3.val,(@F.value_object_1 v4).val,v6.val]) r752 marker752))⟩
    have d9 : Return base (.expr v1 v2 (F.spec_function_proto_bind_2_3 v3 v4 v6) v14) := p9.2.2 h9
    exact ⟨d9, oneMore h9⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_function_proto_bind_length_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_function_proto_bind_length_2 v3 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_function_proto_bind_length") (xs:=[v3.val,v4.val]) r758 marker758))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_function_proto_bind_length_2 v3 v4) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_function_proto_bind_3_2 v2 v5) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_function_proto_bind_3_2 v2 v5) v6) := ⟨origin.1, (.inl ((node (k:="spec_function_proto_bind_3") (xs:=[v2.val,v5.val]) r753 marker753 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_function_proto_bind_3_2 v2 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_function_proto_bind_3_2 v3 (@F.ret_2 .t_int v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "spec_function_proto_bind_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="spec_function_proto_bind_3") (xs:=[v3.val,(@F.ret_2 .t_int v1 v4).val]) r753 marker753 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_function_proto_bind_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_function_proto_bind_4_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_function_proto_bind_4_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_function_proto_bind_4") (xs:=[v3.val,v4.val]) r754 marker754))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_function_proto_bind_4_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 _g1 g2 _entry _result origin prior => by
    have z3 : Retains base v1.val := Reach.write v0 v3 (@F.lit27) v5 v1 g2 origin.1
    have p3 : Post base (.expr v1 v2 (F.spec_function_proto_bind_5_1 v3) v6) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_function_proto_bind_5_1 v3) v6) := ⟨z3, (.inl (neutral (k:="spec_function_proto_bind_5") (xs:=[v3.val]) r755 marker755))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_function_proto_bind_5_1 v3) v6) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 (F.lit21) v6 (F.false_0)) v4) := firstChild prior
    have h3 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 (F.lit21) v6 (F.false_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v2.val,(@F.lit21).val,(@F.descriptor_of_attributes_1 v6).val,(@F.false_0).val]) r788 marker788))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 (F.lit21) v6 (F.false_0)) v4) := p3.2.2 h3
    have p4 : Post base (.expr v0 v1 (F.spec_function_proto_bind_6_2 v2 v4) v3) := later prior
    have h4 : Entry base (.expr v0 v1 (F.spec_function_proto_bind_6_2 v2 v4) v3) := ⟨origin.1, (.inl ((node (k:="spec_function_proto_bind_6") (xs:=[v2.val,v4.val]) r756 marker756 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v0 v1 (F.spec_function_proto_bind_6_2 v2 v4) v3) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 _v6 v7 v8 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_function_proto_bind_6_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))) (Site.first (Site.rest (Site.inputs "spec_function_proto_bind_6" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_function_proto_bind_6") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val]) r756 marker756 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_function_proto_bind_6" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] i3))))
    have p3 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 (F.lit19) v7 (F.false_0)) v5) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 (F.lit19) v7 (F.false_0)) v5) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v3.val,(@F.lit19).val,(@F.descriptor_of_attributes_1 v7).val,(@F.false_0).val]) r788 marker788))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 (F.lit19) v7 (F.false_0)) v5) := p3.2.2 h3
    have p4 : Post base (.expr v1 v2 (F.spec_function_proto_bind_7_2 v3 v5) v4) := later prior
    have h4 : Entry base (.expr v1 v2 (F.spec_function_proto_bind_7_2 v3 v5) v4) := ⟨z3, (.inl ((node (k:="spec_function_proto_bind_7") (xs:=[v3.val,v5.val]) r757 marker757 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_function_proto_bind_7_2 v3 v5) v4) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.spec_function_proto_bind_7_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (Site.first (Site.rest (Site.inputs "spec_function_proto_bind_7" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_function_proto_bind_7") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val]) r757 marker757 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_function_proto_bind_7" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) result).mpr z3), noMore⟩)
  (fun v0 v1 _v2 _v3 _v4 v5 _v6 v7 v8 v9 _g1 _g2 _g3 _g4 _entry _result origin prior => by
    have p5 : Post base (.expr v0 v1 (F.spec_call_3 v8 v7 v9) v5) := firstChild prior
    have h5 : Entry base (.expr v0 v1 (F.spec_call_3 v8 v7 v9) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call") (xs:=[v8.val,v7.val,v9.val]) r543 marker543))⟩
    have d5 : Return base (.expr v0 v1 (F.spec_call_3 v8 v7 v9) v5) := p5.2.2 h5
    exact ⟨d5, oneMore h5⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_construct_1_after_bind_3 v2 v3 v5) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_construct_1_after_bind_3 v2 v3 v5) v4) := ⟨origin.1, (.inl (neutral (k:="spec_construct_1_after_bind") (xs:=[v2.val,v3.val,v5.val]) r660 marker660))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_construct_1_after_bind_3 v2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 v5 v6 _v7 v8 _g1 _g2 _g3 _entry _result origin prior => by
    have p4 : Post base (.expr v0 v1 (F.spec_construct_1_3 v4 v6 v8) v5) := firstChild prior
    have h4 : Entry base (.expr v0 v1 (F.spec_construct_1_3 v4 v6 v8) v5) := ⟨origin.1, (.inl (neutral (k:="spec_construct_1") (xs:=[v4.val,v6.val,v8.val]) r659 marker659))⟩
    have d4 : Return base (.expr v0 v1 (F.spec_construct_1_3 v4 v6 v8) v5) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  (fun v0 v1 _v2 _v3 _v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_function_has_instance_after_bind_1_2 v2 v3) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_function_has_instance_after_bind_1_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_function_has_instance_after_bind_1") (xs:=[v2.val,v3.val]) r741 marker741))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_function_has_instance_after_bind_1_2 v2 v3) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  step

end JsProof.JSCert.Typed.Reach
