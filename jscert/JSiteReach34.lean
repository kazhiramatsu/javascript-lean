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

theorem transferFamily34 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family34 cfg g xs) : Transfer base g xs :=
  Execution.Family34.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_to_string_1 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_string_1 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[v3.val]) r898 marker898))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_string_1 v3) v4) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_build_error_2_2 v2 v4) v5) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_build_error_2_2 v2 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_build_error_2") (xs:=[v2.val,v4.val]) r542 marker542 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_build_error_2_2 v2 v4) v5) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 _v3 v4 v5 g1 entry result origin _prior => by
    have i3 : (@F.spec_build_error_2_2 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (Site.first (Site.rest (Site.inputs "spec_build_error_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_build_error_2") (xs:=[v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r542 marker542 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_build_error_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))
    have z4 : Retains base v2.val := Reach.write v1 v4 (@F.lit28) (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 v5)) (@F.true_0) (@F.false_0) (@F.true_0))) v2 g1 z3
    exact ⟨((Reach.outState v2 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) result).mpr z4), noMore⟩)
  (fun v0 v1 v2 v3 _v4 _v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_build_error") (xs:=[(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))).val,v2.val]) r540 marker540))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 _v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_build_error") (xs:=[(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_error_proto_0))).val,v2.val]) r540 marker540))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_error_proto_0) v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_call_error_proto_to_string_1_1 v3) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_call_error_proto_to_string_1_1 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_error_proto_to_string_1") (xs:=[v3.val]) r592 marker592))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_call_error_proto_to_string_1_1 v3) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit29)) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit29)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_object_get") (xs:=[v2.val,(@F.lit29).val]) r828 marker828))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_get_2 v2 (F.lit29)) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_error_proto_to_string_2_2 v2 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_error_proto_to_string_2_2 v2 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_call_error_proto_to_string_2") (xs:=[v2.val,v3.val]) r593 marker593 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_error_proto_to_string_2_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 entry _result origin prior => by
    have i3 : (@F.spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (Site.first (Site.rest (Site.inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_error_proto_to_string_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val]) r593 marker593 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 (F.out_ter_2 v1 (F.lit9))) v4) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 (F.out_ter_2 v1 (F.lit9))) v4) := ⟨z3, (.inl ((node (k:="spec_call_error_proto_to_string_3") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))))).val]) r594 marker594 p1.1.2.2).mpr ⟨fun _ => ((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9))))) (Site.first (Site.rest (Site.inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit9)))))).val] p1.1.2.2)))).mpr z3), trivial⟩))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 (F.out_ter_2 v1 (F.lit9))) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_error_proto_to_string_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_error_proto_to_string_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r593 marker593 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_error_proto_to_string_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))
    have p2 : Post base (.expr v1 v2 (F.spec_to_string_1 v4) v5) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_to_string_1 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_string") (xs:=[v4.val]) r898 marker898))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_to_string_1 v4) v5) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 v5) v6) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 v5) v6) := ⟨z3, (.inl ((node (k:="spec_call_error_proto_to_string_3") (xs:=[v3.val,v5.val]) r594 marker594 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_call_error_proto_to_string_3_2 v3 v5) v6) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_error_proto_to_string_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.rest (Site.inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="spec_call_error_proto_to_string_3") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r594 marker594 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_call_error_proto_to_string_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit28)) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit28)) v5) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,(@F.lit28).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit28)) v5) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_error_proto_to_string_4_3 v3 v4 v5) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_error_proto_to_string_4_3 v3 v4 v5) v6) := ⟨z3, (.inl ((node (k:="spec_call_error_proto_to_string_4") (xs:=[v3.val,v4.val,v5.val]) r595 marker595 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_error_proto_to_string_4_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_error_proto_to_string_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val]) r595 marker595 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5) := ⟨z3, (.inl ((node (k:="spec_call_error_proto_to_string_5") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val]) r596 marker596 p1.1.2.2).mpr ⟨fun _ => ((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val] p1.1.2.2))))).mpr z3), trivial⟩))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_error_proto_to_string_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_error_proto_to_string_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r595 marker595 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_to_string_1 v5) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_to_string_1 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_to_string") (xs:=[v5.val]) r898 marker898))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_to_string_1 v5) v6) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 v6) v7) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 v6) v7) := ⟨z3, (.inl ((node (k:="spec_call_error_proto_to_string_5") (xs:=[v3.val,v4.val,v6.val]) r596 marker596 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_call_error_proto_to_string_5_3 v3 v4 v6) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_error_proto_to_string_5") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val]) r596 marker596 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5) := ⟨z3, (.inl ((node (k:="spec_call_error_proto_to_string_6") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val]) r597 marker597 p1.1.2.2).mpr ⟨fun _ => ((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1))))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit1)))))).val] p1.1.2.2))))).mpr z3), trivial⟩))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 (F.out_ter_2 v1 (F.lit1))) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_error_proto_to_string_5_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_error_proto_to_string_5") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r596 marker596 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_5" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_to_string_1 v5) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_to_string_1 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_to_string") (xs:=[v5.val]) r898 marker898))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_to_string_1 v5) v6) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 v6) v7) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 v6) v7) := ⟨z3, (.inl ((node (k:="spec_call_error_proto_to_string_6") (xs:=[v3.val,v4.val,v6.val]) r597 marker597 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_call_error_proto_to_string_6_3 v3 v4 v6) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 _g1 entry result origin _prior => by
    have i3 : (@F.spec_call_error_proto_to_string_6_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_error_proto_to_string_6") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r597 marker597 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_error_proto_to_string_6" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _v5 _v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_build_error") (xs:=[(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))).val,v2.val]) r540 marker540))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_build_error") (xs:=[(@F.value_object_1 (show E .t_object_loc from (@F.prealloc_native_error_proto_1 v4))).val,v2.val]) r540 marker540))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_build_error_2 (F.prealloc_native_error_proto_1 v4) v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 _v1 v2 _v3 _v4 g1 _entry _result _origin _prior => by
    exact False.elim (Visible.disabled v2 g1))
  (fun _v0 _v1 v2 _v3 _v4 _v5 g1 _entry _result _origin _prior => by
    exact False.elim (Visible.disabled v2 g1))
  (fun α _v0 _v1 v2 v4 g1 _g2 _g3 _entry _result origin _prior => by
    exact ⟨abnormalReply α v4 (fromAbort origin.2 (OutSelection.spec v2 v4 g1).2.1 (OutSelection.spec v2 v4 g1).2.2), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_number") (xs:=[v2.val]) r891 marker891))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_to_int32_1_1 v3) v4) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_int32_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_to_int32_1") (xs:=[v3.val]) r887 marker887 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_int32_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_to_int32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) (Site.first (Site.inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))).mp (availableSlot ((readNode (k:="spec_to_int32_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val]) r887 marker887 i3) origin.2).1 (Site.first (Site.inputs "spec_to_int32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))
    exact ⟨((Reach.returned v1 (@F.JsNumber_to_int32_1 v3) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_number") (xs:=[v2.val]) r891 marker891))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_to_uint32_1_1 v3) v4) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_uint32_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="spec_to_uint32_1") (xs:=[v3.val]) r902 marker902 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_uint32_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_to_uint32_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) (Site.first (Site.inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))).mp (availableSlot ((readNode (k:="spec_to_uint32_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val]) r902 marker902 i3) origin.2).1 (Site.first (Site.inputs "spec_to_uint32_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))
    exact ⟨((Reach.returned v1 (@F.JsNumber_to_uint32_1 v3) result).mpr z3), noMore⟩)
  step

theorem transferFamily35 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family35 cfg g xs) : Transfer base g xs :=
  Execution.Family35.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_convert_twice_2 v2 v3).val.ok = true := entry.2.2
    have p1 : Post base (.expr v0 v1 v2 v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 v2 v4) := ⟨origin.1, (.inl ((readNode (k:="spec_convert_twice") (xs:=[v2.val,v3.val]) r669 marker669 i3) origin.2).2.1)⟩
    have d1 : Return base (.expr v0 v1 v2 v4) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_convert_twice_1_2 v4 v3) v5) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_convert_twice_1_2 v4 v3) v5) := ⟨origin.1, (.inl ((node (k:="spec_convert_twice_1") (xs:=[v4.val,v3.val]) r670 marker670 p2.1.2.2).mpr ⟨fun _ => d1, ((readNode (k:="spec_convert_twice") (xs:=[v2.val,v3.val]) r669 marker669 i3) origin.2).2.2.1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_convert_twice_1_2 v4 v3) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_convert_twice_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (Site.first (Site.inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_convert_twice_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val]) r670 marker670 i3) origin.2).1 (Site.first (Site.inputs "spec_convert_twice_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val] i3)))
    have p1 : Post base (.expr v1 v2 v4 v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 v4 v5) := ⟨z3, (.inl ((readNode (k:="spec_convert_twice_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val,v4.val]) r670 marker670 i3) origin.2).2.1)⟩
    have d1 : Return base (.expr v1 v2 v4 v5) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_convert_twice_2_2 v3 v5) v6) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_convert_twice_2_2 v3 v5) v6) := ⟨z3, (.inl ((node (k:="spec_convert_twice_2") (xs:=[v3.val,v5.val]) r671 marker671 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_convert_twice_2_2 v3 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.spec_convert_twice_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_convert_twice_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r671 marker671 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_convert_twice_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))
    exact ⟨((Reach.returned v1 (@F.sym42 .t_value .t_value v3 v4) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v5) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v5) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v2.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v2) v5) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_expr_get_value_conv_1_2 v3 v5) v4) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_expr_get_value_conv_1_2 v3 v5) v4) := ⟨origin.1, (.inl ((node (k:="spec_expr_get_value_conv_1") (xs:=[v3.val,v5.val]) r727 marker727 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_expr_get_value_conv_1_2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_expr_get_value_conv_1_2 v3 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "spec_expr_get_value_conv_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="spec_expr_get_value_conv_1") (xs:=[v3.val,(@F.ret_2 .t_value v1 v4).val]) r727 marker727 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_expr_get_value_conv_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.alt0 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.alt0 v3 v4) v5) := ⟨z3, (.inl (Reach.alt0 v3 v4 p1.1.2.2))⟩
    have d1 : Return base (.expr v1 v2 (F.alt0 v3 v4) v5) := p1.2.2 h1
    have p2 : Post base (.spec v0 v2 (F.spec_expr_get_value_conv_2_1 v5) v6) := later prior
    have h2 : Entry base (.spec v0 v2 (F.spec_expr_get_value_conv_2_1 v5) v6) := ⟨origin.1, (.inl ((node (k:="spec_expr_get_value_conv_2") (xs:=[v5.val]) r728 marker728 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v2 (F.spec_expr_get_value_conv_2_1 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_expr_get_value_conv_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (Site.first (Site.inputs "spec_expr_get_value_conv_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))).mp (availableSlot ((readNode (k:="spec_expr_get_value_conv_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val]) r728 marker728 i3) origin.2).1 (Site.first (Site.inputs "spec_expr_get_value_conv_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))
    exact ⟨((Reach.value v1 v3 result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_list_expr_1_2 (F.nil_0) v2) v3) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_list_expr_1_2 (F.nil_0) v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_list_expr_1") (xs:=[(@F.nil_0 .t_value).val,v2.val]) r770 marker770))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_list_expr_1_2 (F.nil_0) v2) v3) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.returned v0 v2 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v4.val]) r724 marker724))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v4) v5) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_list_expr_2_3 v2 v5 v3) v6) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_list_expr_2_3 v2 v5 v3) v6) := ⟨origin.1, (.inl ((node (k:="spec_list_expr_2") (xs:=[v2.val,v5.val,v3.val]) r771 marker771 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_list_expr_2_3 v2 v5 v3) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_list_expr_2_3 v4 (@F.ret_2 .t_value v1 v3) v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.rest (Site.inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] i3)))).mp (availableSlot ((readNode (k:="spec_list_expr_2") (xs:=[v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val]) r771 marker771 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_list_expr_2" [v4.val,(@F.ret_2 .t_value v1 v3).val,v5.val] i3))))
    have p1 : Post base (.spec v1 v2 (F.spec_list_expr_1_2 (F.sym38 v4 v3) v5) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_list_expr_1_2 (F.sym38 v4 v3) v5) v6) := ⟨z3, (.inl (neutral (k:="spec_list_expr_1") (xs:=[(@F.sym38 .t_value v4 v3).val,v5.val]) r770 marker770))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_list_expr_1_2 (F.sym38 v4 v3) v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error_spec") (xs:=[(@F.native_error_type_0).val]) r722 marker722))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_to_descriptor_1a_2 v2 v3) v4) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_descriptor_1a_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_descriptor_1a") (xs:=[v2.val,v3.val]) r866 marker866))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_descriptor_1a_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit24)) v2) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit24)) v2) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit24).val]) r841 marker841))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit24)) v2) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_to_descriptor_1b_3 v2 v3 v4) v5) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_descriptor_1b_3 v2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_to_descriptor_1b") (xs:=[v2.val,v3.val,v4.val]) r867 marker867 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_descriptor_1b_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_1b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r867 marker867 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_2a") (xs:=[v3.val,v4.val]) r869 marker869))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_1b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_1b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r867 marker867 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_1b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit24)) v3) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit24)) v3) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v4.val,(@F.lit24).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit24)) v3) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_to_descriptor_1c_3 v3 v4 v5) v6) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_to_descriptor_1c_3 v3 v4 v5) v6) := ⟨z3, (.inl ((node (k:="spec_to_descriptor_1c") (xs:=[v3.val,v4.val,v5.val]) r868 marker868 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_to_descriptor_1c_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 _v5 v6 v7 v8 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_1c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_1c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val]) r868 marker868 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_1c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))
    have p3 : Post base (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v7) v8) := firstChild prior
    have h3 : Entry base (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v7) v8) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_2a") (xs:=[v3.val,v7.val]) r869 marker869))⟩
    have d3 : Return base (.spec v1 v2 (F.spec_to_descriptor_2a_2 v3 v7) v8) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit22)) v2) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit22)) v2) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit22).val]) r841 marker841))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit22)) v2) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_to_descriptor_2b_3 v2 v3 v4) v5) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_descriptor_2b_3 v2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_to_descriptor_2b") (xs:=[v2.val,v3.val,v4.val]) r870 marker870 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_descriptor_2b_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_2b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r870 marker870 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_3a") (xs:=[v3.val,v4.val]) r872 marker872))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_2b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_2b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r870 marker870 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_2b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit22)) v3) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit22)) v3) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v4.val,(@F.lit22).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit22)) v3) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_to_descriptor_2c_3 v3 v4 v5) v6) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_to_descriptor_2c_3 v3 v4 v5) v6) := ⟨z3, (.inl ((node (k:="spec_to_descriptor_2c") (xs:=[v3.val,v4.val,v5.val]) r871 marker871 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_to_descriptor_2c_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 _v5 v6 v7 v8 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_2c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_2c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val]) r871 marker871 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_2c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))
    have p3 : Post base (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v7) v8) := firstChild prior
    have h3 : Entry base (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v7) v8) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_3a") (xs:=[v3.val,v7.val]) r872 marker872))⟩
    have d3 : Return base (.spec v1 v2 (F.spec_to_descriptor_3a_2 v3 v7) v8) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit34)) v2) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit34)) v2) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit34).val]) r841 marker841))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit34)) v2) := p1.2.2 h1
    have p2 : Post base (.spec v0 v1 (F.spec_to_descriptor_3b_3 v2 v3 v4) v5) := later prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_descriptor_3b_3 v2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_to_descriptor_3b") (xs:=[v2.val,v3.val,v4.val]) r873 marker873 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_descriptor_3b_3 v2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_3b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r873 marker873 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_4a") (xs:=[v3.val,v4.val]) r875 marker875))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_3b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_3b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r873 marker873 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_3b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit34)) v3) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit34)) v3) := ⟨z3, (.inl (neutral (k:="spec_object_get") (xs:=[v4.val,(@F.lit34).val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit34)) v3) := p1.2.2 h1
    have p2 : Post base (.spec v1 v2 (F.spec_to_descriptor_3c_3 v3 v4 v5) v6) := later prior
    have h2 : Entry base (.spec v1 v2 (F.spec_to_descriptor_3c_3 v3 v4 v5) v6) := ⟨z3, (.inl ((node (k:="spec_to_descriptor_3c") (xs:=[v3.val,v4.val,v5.val]) r874 marker874 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_to_descriptor_3c_3 v3 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.spec_to_descriptor_3c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))).mp (availableSlot ((readNode (k:="spec_to_descriptor_3c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val]) r874 marker874 i3) origin.2).1 (Site.first (Site.inputs "spec_to_descriptor_3c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))
    have p2 : Post base (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v6) v7) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v6) v7) := ⟨z3, (.inl (neutral (k:="spec_to_descriptor_4a") (xs:=[v3.val,v6.val]) r875 marker875))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_to_descriptor_4a_2 v3 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  step

end JsProof.JSCert.Typed.Reach
