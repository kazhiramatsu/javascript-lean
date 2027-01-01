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

theorem transferFamily36 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family36 cfg g xs) : Transfer base g xs :=
  Execution.Family36.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit35)) v2) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit35)) v2) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit35).val]) r841 marker841))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit35)) v2) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_to_descriptor_4b_3 v2 v3 v4) v5) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_descriptor_4b_3 v2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_to_descriptor_4b") (xs:=[v2.val,v3.val,v4.val]) r876 marker876 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_descriptor_4b_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_4b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r876 marker876 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_5a") (xs:=[v3.val,v4.val]) r878 marker878))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_4b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r876 marker876 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit35)) v3) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit35)) v3) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v4.val,(@F.lit35).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit35)) v3) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_to_descriptor_4c_3 v3 v4 v5) v6) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_to_descriptor_4c_3 v3 v4 v5) v6) := ⟨z3, (.inl ((node (k:="spec_to_descriptor_4c") (xs:=[v3.val,v4.val,v5.val]) r877 marker877 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_to_descriptor_4c_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 _v5 v6 v7 v8 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_4c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_4c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val]) r877 marker877 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))
    have p3 : Post base (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v7) v8) := firstChild prior
    have h3 : Entry base (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v7) v8) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_5a") (xs:=[v3.val,v7.val]) r878 marker878))⟩
    have d3 : Return base (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v7) v8) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit25)) v2) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit25)) v2) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit25).val]) r841 marker841))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit25)) v2) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_to_descriptor_5b_3 v2 v3 v4) v5) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_descriptor_5b_3 v2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_to_descriptor_5b") (xs:=[v2.val,v3.val,v4.val]) r879 marker879 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_descriptor_5b_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_5b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r879 marker879 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_6a") (xs:=[v3.val,v4.val]) r881 marker881))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_5b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r879 marker879 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit25)) v3) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit25)) v3) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v4.val,(@F.lit25).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit25)) v3) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_to_descriptor_5c_3 v3 v4 v5) v6) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_to_descriptor_5c_3 v3 v4 v5) v6) := ⟨z3, (.inl ((node (k:="spec_to_descriptor_5c") (xs:=[v3.val,v4.val,v5.val]) r880 marker880 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_to_descriptor_5c_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_5c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_5c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val]) r880 marker880 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))
    have p2 : Post base (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6) := ⟨z3, (.inl (neutral (k:="spec_error_spec") (xs:=[(@F.native_error_type_0).val]) r722 marker722))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_5c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_5c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val]) r880 marker880 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))
    have p3 : Post base (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v6) v7) := firstChild prior
    have h3 : Entry base (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_6a") (xs:=[v3.val,v6.val]) r881 marker881))⟩
    have d3 : Return base (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v6) v7) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit32)) v2) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit32)) v2) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit32).val]) r841 marker841))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit32)) v2) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_to_descriptor_6b_3 v2 v3 v4) v5) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_descriptor_6b_3 v2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_to_descriptor_6b") (xs:=[v2.val,v3.val,v4.val]) r882 marker882 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_descriptor_6b_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_6b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r882 marker882 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_7") (xs:=[v3.val,v4.val]) r884 marker884))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_6b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r882 marker882 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit32)) v3) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit32)) v3) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v4.val,(@F.lit32).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit32)) v3) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_to_descriptor_6c_3 v3 v4 v5) v6) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_to_descriptor_6c_3 v3 v4 v5) v6) := ⟨z3, (.inl ((node (k:="spec_to_descriptor_6c") (xs:=[v3.val,v4.val,v5.val]) r883 marker883 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_to_descriptor_6c_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_6c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_6c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val]) r883 marker883 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))
    have p2 : Post base (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6) := ⟨z3, (.inl (neutral (k:="spec_error_spec") (xs:=[(@F.native_error_type_0).val]) r722 marker722))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_6c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_6c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val]) r883 marker883 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))
    have p3 : Post base (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v6) v7) := firstChild prior
    have h3 : Entry base (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_7") (xs:=[v3.val,v6.val]) r884 marker884))⟩
    have d3 : Return base (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v6) v7) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error_spec") (xs:=[(@F.native_error_type_0).val]) r722 marker722))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.returned v0 v3 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_1_3 v4 v2 v3) v5) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_1_3 v4 v2 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop_1") (xs:=[v4.val,v2.val,v3.val]) r833 marker833))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_1_3 v4 v2 v3) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_2_3 v2 v3 v4) v5) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_2_3 v2 v3 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop_2") (xs:=[v2.val,v3.val,v4.val]) r834 marker834))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_2_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _entry result origin _prior => by
    exact ⟨((Reach.descriptor v0 (@F.full_descriptor_undef_0) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 _v2 _v3 v4 _entry result origin _prior => by
    exact ⟨((Reach.returned v0 (@F.full_descriptor_some_1 v4) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop_1") (xs:=[(@F.builtin_get_own_prop_default_0).val,v2.val,v3.val]) r833 marker833))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_args_obj_get_own_prop_1_3 v2 v3 v5) v4) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_args_obj_get_own_prop_1_3 v2 v3 v5) v4) := ⟨origin.1, (.inl ((node (k:="spec_args_obj_get_own_prop_1") (xs:=[v2.val,v3.val,v5.val]) r499 marker499 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_args_obj_get_own_prop_1_3 v2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.spec_args_obj_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_undef_0) (Site.first (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))))).mp (availableSlot ((readNode (k:="spec_args_obj_get_own_prop_1") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r499 marker499 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))))
    exact ⟨((Reach.returned v1 (@F.full_descriptor_undef_0) result).mpr z3), noMore⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_get_own_prop_1_3 v4 v5 (@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6))).val.ok = true := entry.2.2
    have z3 : Retains base v2.val := (Reach.returned v2 (@F.full_descriptor_some_1 v6) (Site.first (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] i3))))).mp (availableSlot ((readNode (k:="spec_args_obj_get_own_prop_1") (xs:=[v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val]) r499 marker499 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] i3)))))
    have p2 : Post base (.spec v2 v3 (F.spec_object_get_own_prop_2 v0 v5) v8) := firstChild prior
    have h2 : Entry base (.spec v2 v3 (F.spec_object_get_own_prop_2 v0 v5) v8) := ⟨z3, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v0.val,v5.val]) r832 marker832))⟩
    have d2 : Return base (.spec v2 v3 (F.spec_object_get_own_prop_2 v0 v5) v8) := p2.2.2 h2
    have p3 : Post base (.spec v2 v3 (F.spec_args_obj_get_own_prop_2_5 v4 v5 v0 v6 v8) v7) := later prior
    have h3 : Entry base (.spec v2 v3 (F.spec_args_obj_get_own_prop_2_5 v4 v5 v0 v6 v8) v7) := ⟨z3, (.inl ((node (k:="spec_args_obj_get_own_prop_2") (xs:=[v4.val,v5.val,v0.val,(@F.full_descriptor_some_1 v6).val,v8.val]) r500 marker500 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.spec v2 v3 (F.spec_args_obj_get_own_prop_2_5 v4 v5 v0 v6 v8) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_get_own_prop_2_5 v4 v5 v6 (@F.full_descriptor_some_1 v7) (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_some_1 v8) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3))))))).mp (availableSlot ((readNode (k:="spec_args_obj_get_own_prop_2") (xs:=[v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val]) r500 marker500 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)))))))
    have p1 : Post base (.expr v1 v3 (F.spec_object_get_2 v6 v5) v0) := firstChild prior
    have h1 : Entry base (.expr v1 v3 (F.spec_object_get_2 v6 v5) v0) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v6.val,v5.val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v3 (F.spec_object_get_2 v6 v5) v0) := p1.2.2 h1
    have p2 : Post base (.spec v1 v3 (F.spec_args_obj_get_own_prop_3_2 v7 v0) v9) := later prior
    have h2 : Entry base (.spec v1 v3 (F.spec_args_obj_get_own_prop_3_2 v7 v0) v9) := ⟨z3, (.inl ((node (k:="spec_args_obj_get_own_prop_3") (xs:=[(@F.full_descriptor_some_1 v7).val,v0.val]) r501 marker501 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v3 (F.spec_args_obj_get_own_prop_3_2 v7 v0) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

theorem transferFamily37 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family37 cfg g xs) : Transfer base g xs :=
  Execution.Family37.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_get_own_prop_3_2 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)) (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v3.val := (Reach.outState v3 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_args_obj_get_own_prop_3") (xs:=[(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r501 marker501 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))
    have p1 : Post base (.spec v3 v1 (F.spec_args_obj_get_own_prop_4_1 (F.attributes_data_with_value_2 v2 v4)) v5) := firstChild prior
    have h1 : Entry base (.spec v3 v1 (F.spec_args_obj_get_own_prop_4_1 (F.attributes_data_with_value_2 v2 v4)) v5) := ⟨z3, (.inl (neutral (k:="spec_args_obj_get_own_prop_4") (xs:=[(@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4))).val]) r502 marker502))⟩
    have d1 : Return base (.spec v3 v1 (F.spec_args_obj_get_own_prop_4_1 (F.attributes_data_with_value_2 v2 v4)) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_args_obj_get_own_prop_2_5 v3 v4 v5 (@F.full_descriptor_some_1 v6) (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.returned v0 (@F.full_descriptor_undef_0) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_own_prop_2" [v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] i3))))))).mp (availableSlot ((readNode (k:="spec_args_obj_get_own_prop_2") (xs:=[v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val]) r500 marker500 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_args_obj_get_own_prop_2" [v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] i3)))))))
    have p1 : Post base (.spec v0 v2 (F.spec_args_obj_get_own_prop_4_1 v6) v7) := firstChild prior
    have h1 : Entry base (.spec v0 v2 (F.spec_args_obj_get_own_prop_4_1 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_args_obj_get_own_prop_4") (xs:=[(@F.full_descriptor_some_1 v6).val]) r502 marker502))⟩
    have d1 : Return base (.spec v0 v2 (F.spec_args_obj_get_own_prop_4_1 v6) v7) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.returned v0 (@F.full_descriptor_some_1 v2) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop_1") (xs:=[(@F.builtin_get_own_prop_default_0).val,v2.val,v3.val]) r833 marker833))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_string_get_own_prop_1_3 v2 v3 v5) v4) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_string_get_own_prop_1_3 v2 v3 v5) v4) := ⟨origin.1, (.inl ((node (k:="spec_string_get_own_prop_1") (xs:=[v2.val,v3.val,v5.val]) r857 marker857 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_string_get_own_prop_1_3 v2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 entry result origin _prior => by
    have i3 : (@F.spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_some_1 v5) (Site.first (Site.rest (Site.rest (Site.inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] i3))))).mp (availableSlot ((readNode (k:="spec_string_get_own_prop_1") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val]) r857 marker857 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] i3)))))
    exact ⟨((Reach.returned v1 (@F.full_descriptor_some_1 v5) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_undef_0) (Site.first (Site.rest (Site.rest (Site.inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))))).mp (availableSlot ((readNode (k:="spec_string_get_own_prop_1") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r857 marker857 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))))
    have p1 : Post base (.spec v1 v2 (F.spec_to_int32_1 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_int32_1 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_int32") (xs:=[(@F.value_prim_1 (@F.prim_string_1 v4)).val]) r886 marker886))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_int32_1 v4) v5) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_string_get_own_prop_2_3 v3 v4 v5) v6) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_string_get_own_prop_2_3 v3 v4 v5) v6) := ⟨z3, (.inl ((node (k:="spec_string_get_own_prop_2") (xs:=[v3.val,v4.val,v5.val]) r858 marker858 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_string_get_own_prop_2_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.spec_string_get_own_prop_2_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))))).mp (availableSlot ((readNode (k:="spec_string_get_own_prop_2") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val]) r858 marker858 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_to_string_1 (F.abs_1 v5)) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_to_string_1 (F.abs_1 v5)) v6) := ⟨z3, (.inl (neutral (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.abs_1 v5)))).val]) r898 marker898))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_to_string_1 (F.abs_1 v5)) v6) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_string_get_own_prop_3_3 v3 v4 v6) v7) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_string_get_own_prop_3_3 v3 v4 v6) v7) := ⟨z3, (.inl ((node (k:="spec_string_get_own_prop_3") (xs:=[v3.val,v4.val,v6.val]) r859 marker859 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_string_get_own_prop_3_3 v3 v4 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry result origin _prior => by
    have i3 : (@F.spec_string_get_own_prop_3_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_string_get_own_prop_3" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_string_get_own_prop_3") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r859 marker859 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_string_get_own_prop_3" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))
    exact ⟨((Reach.returned v1 (@F.full_descriptor_undef_0) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_string_get_own_prop_3_3 v3 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_string_get_own_prop_3" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_string_get_own_prop_3") (xs:=[v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r859 marker859 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_string_get_own_prop_3" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))
    have p2 : Post base (.spec v1 v2 (F.spec_string_get_own_prop_4_2 v5 v4) v6) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_string_get_own_prop_4_2 v5 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_string_get_own_prop_4") (xs:=[v5.val,v4.val]) r860 marker860))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_string_get_own_prop_4_2 v5 v4) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_to_int32_1 v2) v4) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_to_int32_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_int32") (xs:=[(@F.value_prim_1 (@F.prim_string_1 v2)).val]) r886 marker886))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_to_int32_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_string_get_own_prop_5_2 v3 v4) v5) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_string_get_own_prop_5_2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_string_get_own_prop_5") (xs:=[v3.val,v4.val]) r861 marker861 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_string_get_own_prop_5_2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_string_get_own_prop_5_2 v3 (@F.ret_2 .t_int v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="spec_string_get_own_prop_5") (xs:=[v3.val,(@F.ret_2 .t_int v1 v4).val]) r861 marker861 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))
    have p2 : Post base (.spec v1 v2 (F.spec_string_get_own_prop_6_3 v3 v4 v5) v6) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_string_get_own_prop_6_3 v3 v4 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_string_get_own_prop_6") (xs:=[v3.val,v4.val,v5.val]) r862 marker862))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_string_get_own_prop_6_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _gextra1 _entry result origin _prior => by
    exact ⟨((Reach.returned v0 (@F.full_descriptor_undef_0) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 v2 v3 _v4 _g1 _gextra1 _entry result origin _prior => by
    exact ⟨((Reach.returned v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0)))) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.returned v0 v2 result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_ref_0)) v3) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_ref_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error_spec") (xs:=[(@F.native_error_ref_0).val]) r722 marker722))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_ref_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _g2 _g3 _entry _result origin prior => by
    have p4 : Post base (.expr v1 v2 (F.spec_prim_value_get_2 v0 (F.ref_name_1 v3)) v4) := firstChild prior
    have h4 : Entry base (.expr v1 v2 (F.spec_prim_value_get_2 v0 (F.ref_name_1 v3)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_prim_value_get") (xs:=[v0.val,(@F.ref_name_1 v3).val]) r851 marker851))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_prim_value_get_2 v0 (F.ref_name_1 v3)) v4) := p4.2.2 h4
    have p5 : Post base (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5) := later prior
    have h5 : Entry base (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_get_value_ref_b_1") (xs:=[v4.val]) r763 marker763 p5.1.2.2).mpr ⟨fun _ => d4, trivial⟩))⟩
    have d5 : Return base (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5) := p5.2.2 h5
    exact ⟨d5, twoMore h4 h5⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _g2 _g3 _entry _result origin prior => by
    have p4 : Post base (.expr v1 v2 (F.spec_object_get_2 v0 (F.ref_name_1 v3)) v4) := firstChild prior
    have h4 : Entry base (.expr v1 v2 (F.spec_object_get_2 v0 (F.ref_name_1 v3)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_get") (xs:=[v0.val,(@F.ref_name_1 v3).val]) r828 marker828))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_object_get_2 v0 (F.ref_name_1 v3)) v4) := p4.2.2 h4
    have p5 : Post base (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5) := later prior
    have h5 : Entry base (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_get_value_ref_b_1") (xs:=[v4.val]) r763 marker763 p5.1.2.2).mpr ⟨fun _ => d4, trivial⟩))⟩
    have d5 : Return base (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5) := p5.2.2 h5
    exact ⟨d5, twoMore h4 h5⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_get_value_ref_b_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (Site.first (Site.inputs "spec_get_value_ref_b_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))).mp (availableSlot ((readNode (k:="spec_get_value_ref_b_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val]) r763 marker763 i3) origin.2).1 (Site.first (Site.inputs "spec_get_value_ref_b_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))
    exact ⟨((Reach.returned v1 v3 result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v1 v2 (F.spec_env_record_get_binding_value_3 v0 (F.ref_name_1 v3) (F.ref_strict_1 v3)) v4) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_env_record_get_binding_value_3 v0 (F.ref_name_1 v3) (F.ref_strict_1 v3)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_get_binding_value") (xs:=[v0.val,(@F.ref_name_1 v3).val,(@F.ref_strict_1 v3).val]) r703 marker703))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_env_record_get_binding_value_3 v0 (F.ref_name_1 v3) (F.ref_strict_1 v3)) v4) := p2.2.2 h2
    have p3 : Post base (.spec v1 v2 (F.spec_get_value_ref_c_1_1 v4) v5) := later prior
    have h3 : Entry base (.spec v1 v2 (F.spec_get_value_ref_c_1_1 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_get_value_ref_c_1") (xs:=[v4.val]) r764 marker764 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.spec v1 v2 (F.spec_get_value_ref_c_1_1 v4) v5) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_get_value_ref_c_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (Site.first (Site.inputs "spec_get_value_ref_c_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))).mp (availableSlot ((readNode (k:="spec_get_value_ref_c_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val]) r764 marker764 i3) origin.2).1 (Site.first (Site.inputs "spec_get_value_ref_c_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))
    exact ⟨((Reach.returned v1 v3 result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 v2 v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 v2 v3) := ⟨origin.1, (.inl (expression v2 p1.1.2.2))⟩
    have d1 : Return base (.expr v0 v1 v2 v3) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_expr_get_value_1_1 v3) v4) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_expr_get_value_1") (xs:=[v3.val]) r725 marker725 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_expr_get_value_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 entry _result origin prior => by
    have i3 : (@F.spec_expr_get_value_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.inputs "spec_expr_get_value_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))).mp (availableSlot ((readNode (k:="spec_expr_get_value_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r725 marker725 i3) origin.2).1 (Site.first (Site.inputs "spec_expr_get_value_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_get_value_1 v3) v4) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_get_value_1 v3) v4) := ⟨z3, (.inl (neutral (k:="spec_get_value") (xs:=[v3.val]) r762 marker762))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_get_value_1 v3) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 _v3 v4 _g1 _entry result origin _prior => by
    exact ⟨((Reach.returned v0 v4 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_lexical_env_get_identifier_ref_1_4 v2 v3 v4 v5) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_lexical_env_get_identifier_ref_1_4 v2 v3 v4 v5) v6) := ⟨origin.1, (.inl (neutral (k:="spec_lexical_env_get_identifier_ref_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r767 marker767))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_lexical_env_get_identifier_ref_1_4 v2 v3 v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  step

end JsProof.JSCert.Typed.Reach
