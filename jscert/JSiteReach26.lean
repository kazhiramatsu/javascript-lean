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

theorem transferFamily26 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family26 cfg g xs) : Transfer base g xs :=
  Execution.Family26.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_object_seal_4_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_seal_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_object_seal_4") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val]) r654 marker654 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_seal_4" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_object_seal_2_2 v3 v4) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_object_seal_2_2 v3 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_call_object_seal_2") (xs:=[v3.val,v4.val]) r652 marker652))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_object_seal_2_2 v3 v4) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 v3 g1 _entry result origin _prior => by
    have z3 : Retains base v1.val := Reach.extensible (@F.false_0) v0 v3 v1 g1 origin.1
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 _v4 _v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_freeze_1_1 v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_freeze_1_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_freeze_1") (xs:=[v2.val]) r619 marker619))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_freeze_1_1 v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_freeze_2_2 v2 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_freeze_2_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_freeze_2") (xs:=[v2.val,v3.val]) r620 marker620))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_freeze_2_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v2.val,v4.val]) r832 marker832))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_freeze_3_4 v2 v4 v3 v6) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_freeze_3_4 v2 v4 v3 v6) v5) := ⟨origin.1, (.inl ((node (k:="spec_call_object_freeze_3") (xs:=[v2.val,v4.val,v3.val,v6.val]) r621 marker621 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_freeze_3_4 v2 v4 v3 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_object_freeze_3_4 v6 v7 v5 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 v3) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))).mp (availableSlot ((readNode (k:="spec_call_object_freeze_3") (xs:=[v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r621 marker621 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_call_object_freeze_3" [v6.val,v7.val,v5.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))))))
    have p2 : Post base (.expr v1 v2 (F.spec_call_object_freeze_4_4 v6 v7 v5 v4) v8) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_object_freeze_4_4 v6 v7 v5 v4) v8) := ⟨z3, (.inl (neutral (k:="spec_call_object_freeze_4") (xs:=[v6.val,v7.val,v5.val,(@F.full_descriptor_some_1 v4).val]) r622 marker622))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_object_freeze_4_4 v6 v7 v5 v4) v8) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_4 v5 v6 (F.descriptor_of_attributes_1 v3) (F.throw_true_0)) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_4 v5 v6 (F.descriptor_of_attributes_1 v3) (F.throw_true_0)) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v5.val,v6.val,(@F.descriptor_of_attributes_1 v3).val,(@F.throw_true_0).val]) r788 marker788))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_4 v5 v6 (F.descriptor_of_attributes_1 v3) (F.throw_true_0)) v7) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_call_object_freeze_5_3 v5 v4 v7) v8) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_call_object_freeze_5_3 v5 v4 v7) v8) := ⟨origin.1, (.inl ((node (k:="spec_call_object_freeze_5") (xs:=[v5.val,v4.val,v7.val]) r623 marker623 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_call_object_freeze_5_3 v5 v4 v7) v8) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_object_freeze_5_3 v4 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_freeze_5" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_object_freeze_5") (xs:=[v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val]) r623 marker623 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_freeze_5" [v4.val,v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_call_object_freeze_2_2 v4 v3) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_call_object_freeze_2_2 v4 v3) v6) := ⟨z3, (.inl (neutral (k:="spec_call_object_freeze_2") (xs:=[v4.val,v3.val]) r620 marker620))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_call_object_freeze_2_2 v4 v3) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 v3 g1 _entry result origin _prior => by
    have z3 : Retains base v1.val := Reach.extensible (@F.false_0) v0 v3 v1 g1 origin.1
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 _v4 _v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_prevent_extensions_1_1 v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_prevent_extensions_1_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_prevent_extensions_1") (xs:=[v2.val]) r637 marker637))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_prevent_extensions_1_1 v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 v5 g1 g2 g3 _entry result origin _prior => by
    have z3 : Retains base v1.val := move g3 (objectWrite v0 v5 v4 (replaced g1 g2 (Reach.extension v3 (@F.false_0))) (by exact (@total_object_write_3 v0 v5 v4 (first (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1))) (Witness.total v5 rfl) (transfer g2 (by exact (@total_object_with_extension_2 v3 (@F.false_0) (first (rest (rest (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1))))) (@total_false_0).2 (shapeObj v3 (Stored.objectFits v3 (first (rest (rest (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1)))))))).2)) (by rw [widthState v0 (Stored.stateFits v0 (first (inputs "object_binds" [v0.val,v5.val,v3.val] (positive g1))))]; decide)).2) origin.1)
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v5))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 _v4 _v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_is_sealed_1_1 v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_is_sealed_1_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_is_sealed_1") (xs:=[v2.val]) r633 marker633))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_is_sealed_1_1 v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_is_sealed_2_2 v2 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_is_sealed_2_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_is_sealed_2") (xs:=[v2.val,v3.val]) r634 marker634))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_is_sealed_2_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v2.val,v4.val]) r832 marker832))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_is_sealed_3_3 v2 v3 v6) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_is_sealed_3_3 v2 v3 v6) v5) := ⟨origin.1, (.inl ((node (k:="spec_call_object_is_sealed_3") (xs:=[v2.val,v3.val,v6.val]) r635 marker635 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_is_sealed_3_3 v2 v3 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry result origin _prior => by
    have i3 : (@F.spec_call_object_is_sealed_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 v3) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_object_is_sealed_3") (xs:=[v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r635 marker635 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_object_is_sealed_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 v3) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_object_is_sealed_3") (xs:=[v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r635 marker635 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_is_sealed_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_call_object_is_sealed_2_2 v5 v4) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_object_is_sealed_2_2 v5 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_call_object_is_sealed_2") (xs:=[v5.val,v4.val]) r634 marker634))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_object_is_sealed_2_2 v5 v4) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 _v4 _v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_is_frozen_1_1 v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_is_frozen_1_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_is_frozen_1") (xs:=[v2.val]) r628 marker628))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_is_frozen_1_1 v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v2 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_is_frozen_2") (xs:=[v2.val,v3.val]) r629 marker629))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v2 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v2.val,v4.val]) r832 marker832))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_is_frozen_3_3 v2 v3 v6) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_is_frozen_3_3 v2 v3 v6) v5) := ⟨origin.1, (.inl ((node (k:="spec_call_object_is_frozen_3") (xs:=[v2.val,v3.val,v6.val]) r630 marker630 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_is_frozen_3_3 v2 v3 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

theorem transferFamily27 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family27 cfg g xs) : Transfer base g xs :=
  Execution.Family27.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_object_is_frozen_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 v3) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_object_is_frozen_3") (xs:=[v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r630 marker630 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_call_object_is_frozen_4_3 v5 v4 v3) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_object_is_frozen_4_3 v5 v4 v3) v6) := ⟨z3, (.inl (neutral (k:="spec_call_object_is_frozen_4") (xs:=[v5.val,v4.val,(@F.full_descriptor_some_1 v3).val]) r631 marker631))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_object_is_frozen_4_3 v5 v4 v3) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_call_object_is_frozen_3_3 v5 v4 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 v3) (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))))).mp (availableSlot ((readNode (k:="spec_call_object_is_frozen_3") (xs:=[v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r630 marker630 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_call_object_is_frozen_3" [v5.val,v4.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_call_object_is_frozen_5_3 v5 v4 v3) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_object_is_frozen_5_3 v5 v4 v3) v6) := ⟨z3, (.inl (neutral (k:="spec_call_object_is_frozen_5") (xs:=[v5.val,v4.val,(@F.full_descriptor_some_1 v3).val]) r632 marker632))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_object_is_frozen_5_3 v5 v4 v3) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_is_frozen_5_3 v4 v3 v2) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_is_frozen_5_3 v4 v3 v2) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_is_frozen_5") (xs:=[v4.val,v3.val,(@F.full_descriptor_some_1 v2).val]) r632 marker632))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_is_frozen_5_3 v4 v3 v2) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v4 v3) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v4 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_is_frozen_2") (xs:=[v4.val,v3.val]) r629 marker629))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_is_frozen_2_2 v4 v3) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.negb_1 v3))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 _v4 _v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_is_extensible_1_1 v2) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_is_extensible_1_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_is_extensible_1") (xs:=[v2.val]) r627 marker627))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_is_extensible_1_1 v2) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 _v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_call_object_proto_to_string_1_1 v2) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_call_object_proto_to_string_1_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_proto_to_string_1") (xs:=[v2.val]) r649 marker649))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_call_object_proto_to_string_1_1 v2) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit16)))))) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.sym37 (@F.lit15)))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v2.val]) r894 marker894))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_call_object_proto_to_string_2_1 v4) v3) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_call_object_proto_to_string_2_1 v4) v3) := ⟨origin.1, (.inl ((node (k:="spec_call_object_proto_to_string_2") (xs:=[v4.val]) r650 marker650 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_call_object_proto_to_string_2_1 v4) v3) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 _v5 _g1 _g2 entry result origin _prior => by
    have i3 : (@F.spec_call_object_proto_to_string_2_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "spec_call_object_proto_to_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_proto_to_string_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val]) r650 marker650 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_proto_to_string_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 _v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v2.val]) r894 marker894))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_object_1 v2) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_to_string_1 v2) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_to_string_1 v2) v6) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[v2.val]) r898 marker898))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_to_string_1 v2) v6) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_call_object_proto_has_own_prop_1_2 v6 v3) v5) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_call_object_proto_has_own_prop_1_2 v6 v3) v5) := ⟨origin.1, (.inl ((node (k:="spec_call_object_proto_has_own_prop_1") (xs:=[v6.val,v3.val]) r638 marker638 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_call_object_proto_has_own_prop_1_2 v6 v3) v5) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_object_proto_has_own_prop_1_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))) v3).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_proto_has_own_prop_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val]) r638 marker638 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_proto_has_own_prop_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val,v3.val] i3)))
    have p1 : Post base (.expr v1 v2 (F.spec_to_object_1 v3) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_to_object_1 v3) v6) := ⟨z3, (.inl (neutral (k:="spec_to_object") (xs:=[v3.val]) r894 marker894))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_to_object_1 v3) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_2_2 v6 v4) v5) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_2_2 v6 v4) v5) := ⟨z3, (.inl ((node (k:="spec_call_object_proto_has_own_prop_2") (xs:=[v6.val,v4.val]) r639 marker639 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_2_2 v6 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_call_object_proto_has_own_prop_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "spec_call_object_proto_has_own_prop_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_proto_has_own_prop_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r639 marker639 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_proto_has_own_prop_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))
    have p1 : Post base (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := ⟨z3, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v3.val,v4.val]) r832 marker832))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_3_1 v6) v5) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_3_1 v6) v5) := ⟨z3, (.inl ((node (k:="spec_call_object_proto_has_own_prop_3") (xs:=[v6.val]) r640 marker640 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_call_object_proto_has_own_prop_3_1 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 entry result origin _prior => by
    have i3 : (@F.spec_call_object_proto_has_own_prop_3_1 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_undef_0) (Site.first (Site.inputs "spec_call_object_proto_has_own_prop_3" [(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_proto_has_own_prop_3") (xs:=[(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r640 marker640 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_proto_has_own_prop_3" [(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr z3), noMore⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_call_object_proto_has_own_prop_3_1 (@F.dret_2 v1 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 v3) (Site.first (Site.inputs "spec_call_object_proto_has_own_prop_3" [(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3))).mp (availableSlot ((readNode (k:="spec_call_object_proto_has_own_prop_3") (xs:=[(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val]) r640 marker640 i3) origin.2).1 (Site.first (Site.inputs "spec_call_object_proto_has_own_prop_3" [(@F.dret_2 v1 (@F.full_descriptor_some_1 v3)).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 _v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_1_2 v4 v2) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_1_2 v4 v2) v5) := ⟨origin.1, (.inl (neutral (k:="spec_call_object_proto_is_prototype_of_2_1") (xs:=[v4.val,v2.val]) r641 marker641))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_1_2 v4 v2) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_object_1 v3) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_object_1 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_object") (xs:=[v3.val]) r894 marker894))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_object_1 v3) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_2_2 v4 v2) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_2_2 v4 v2) v5) := ⟨origin.1, (.inl ((node (k:="spec_call_object_proto_is_prototype_of_2_2") (xs:=[v4.val,v2.val]) r642 marker642 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_2_2 v4 v2) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

end JsProof.JSCert.Typed.Reach
