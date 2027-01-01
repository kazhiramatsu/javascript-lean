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

theorem transferFamily12 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family12 cfg g xs) : Transfer base g xs :=
  Execution.Family12.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 _v1 v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outVoid v0 result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_get_1_4 v4 v2 v2 v3) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_get_1_4 v4 v2 v2 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_1") (xs:=[v4.val,(@F.value_object_1 v2).val,v2.val,v3.val]) r829 marker829))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_get_1_4 v4 v2 v2 v3) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_put_1_6 v6 v2 v2 v3 v4 v5) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_put_1_6 v6 v2 v2 v3 v4 v5) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_put_1") (xs:=[v6.val,(@F.value_object_1 v2).val,v2.val,v3.val,v4.val,v5.val]) r845 marker845))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_put_1_6 v6 v2 v2 v3 v4 v5) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_can_put_1_3 v4 v2 v3) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_can_put_1_3 v4 v2 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_can_put_1") (xs:=[v4.val,v2.val,v3.val]) r775 marker775))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_can_put_1_3 v4 v2 v3) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_has_prop_1_3 v4 v2 v3) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_has_prop_1_3 v4 v2 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_prop_1") (xs:=[v4.val,v2.val,v3.val]) r842 marker842))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_has_prop_1_3 v4 v2 v3) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_delete_1_4 v5 v2 v3 v4) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_delete_1_4 v5 v2 v3 v4) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_delete_1") (xs:=[v5.val,v2.val,v3.val,v4.val]) r826 marker826))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_delete_1_4 v5 v2 v3 v4) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_default_value_1_3 v4 v2 v3) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_default_value_1_3 v4 v2 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_default_value_1") (xs:=[v4.val,v2.val,v3.val]) r781 marker781))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_default_value_1_3 v4 v2 v3) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 v6 v2 v3 v4 v5) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 v6 v2 v3 v4 v5) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_1") (xs:=[v6.val,v2.val,v3.val,v4.val,v5.val]) r789 marker789))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 v6 v2 v3 v4 v5) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_has_instance_1_3 v4 v2 v3) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_has_instance_1_3 v4 v2 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_instance_1") (xs:=[v4.val,v2.val,v3.val]) r840 marker840))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_has_instance_1_3 v4 v2 v3) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_call_1_4 v3 v2 v4 v5) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_call_1_4 v3 v2 v4 v5) v6) := ⟨origin.1, (.inl (neutral (k:="spec_call_1") (xs:=[v3.val,v2.val,v4.val,v5.val]) r544 marker544))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_call_1_4 v3 v2 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_construct_1_3 v3 v2 v4) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_construct_1_3 v3 v2 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_construct_1") (xs:=[v3.val,v2.val,v4.val]) r659 marker659))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_construct_1_3 v3 v2 v4) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 _v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_call_prealloc_3 v2 v4 v5) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_call_prealloc_3 v2 v4 v5) v6) := ⟨origin.1, (.inl (neutral (k:="spec_call_prealloc") (xs:=[v2.val,v4.val,v5.val]) r655 marker655))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_call_prealloc_3 v2 v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 _v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_construct_prealloc_2 v2 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_construct_prealloc_2 v2 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_construct_prealloc") (xs:=[v2.val,v4.val]) r666 marker666))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_construct_prealloc_2 v2 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_prop_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_prop_2 v3 v4) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_prop") (xs:=[v3.val,v4.val]) r835 marker835))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_prop_2 v3 v4) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_get_2_2 v2 v5) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_get_2_2 v2 v5) v6) := ⟨origin.1, (.inl ((node (k:="spec_object_get_2") (xs:=[v2.val,v5.val]) r830 marker830 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_get_2_2 v2 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_undef_0) (Site.first (Site.rest (Site.inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] i3)))).mp (availableSlot ((readNode (k:="spec_object_get_2") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val]) r830 marker830 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) result).mpr z3), noMore⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry result origin _prior => by
    have i3 : (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)) (Site.first (Site.rest (Site.inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_object_get_2") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val]) r830 marker830 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)) (Site.first (Site.rest (Site.inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_object_get_2") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val]) r830 marker830 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_3_2 v3 (F.attributes_accessor_get_1 v4)) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_3_2 v3 (F.attributes_accessor_get_1 v4)) v5) := ⟨z3, (.inl (neutral (k:="spec_object_get_3") (xs:=[v3.val,(@F.attributes_accessor_get_1 v4).val]) r831 marker831))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_3_2 v3 (F.attributes_accessor_get_1 v4)) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 _v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_call_3 v3 v2 (F.nil_0)) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_call_3 v3 v2 (F.nil_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_call") (xs:=[v3.val,v2.val,(@F.nil_0 .t_value).val]) r543 marker543))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_call_3 v3 v2 (F.nil_0)) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v5) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v2.val,v3.val]) r832 marker832))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_can_put_2_3 v2 v3 v5) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_can_put_2_3 v2 v3 v5) v4) := ⟨origin.1, (.inl ((node (k:="spec_object_can_put_2") (xs:=[v2.val,v3.val,v5.val]) r776 marker776 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_can_put_2_3 v2 v3 v5) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 _g1 entry result origin _prior => by
    have i3 : (@F.spec_object_can_put_2_3 v3 v4 (@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5)))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.descriptor v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5)) (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5))).val] i3))))).mp (availableSlot ((readNode (k:="spec_object_can_put_2") (xs:=[v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5))).val]) r776 marker776 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5))).val] i3)))))
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) result).mpr z3), noMore⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 _g1 entry result origin _prior => by
    have i3 : (@F.spec_object_can_put_2_3 v3 v4 (@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)))).val.ok = true := entry.2.2
    have z3 : Retains base v0.val := (Reach.descriptor v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)) (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] i3))))).mp (availableSlot ((readNode (k:="spec_object_can_put_2") (xs:=[v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val]) r776 marker776 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] i3)))))
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) result).mpr z3), noMore⟩)
  step

theorem transferFamily13 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family13 cfg g xs) : Transfer base g xs :=
  Execution.Family13.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_can_put_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_undef_0) (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))))).mp (availableSlot ((readNode (k:="spec_object_can_put_2") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r776 marker776 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_can_put_4_3 v3 v4 v6) v5) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_can_put_4_3 v3 v4 v6) v5) := ⟨z3, (.inl (neutral (k:="spec_object_can_put_4") (xs:=[v3.val,v4.val,v6.val]) r777 marker777))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_can_put_4_3 v3 v4 v6) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 v4 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_prop") (xs:=[v4.val,v3.val]) r835 marker835))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_can_put_5_2 v2 v5) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_can_put_5_2 v2 v5) v6) := ⟨origin.1, (.inl ((node (k:="spec_object_can_put_5") (xs:=[v2.val,v5.val]) r778 marker778 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_can_put_5_2 v2 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.spec_object_can_put_5_2 v3 (@F.dret_2 v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_undef_0) (Site.first (Site.rest (Site.inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] i3)))).mp (availableSlot ((readNode (k:="spec_object_can_put_5") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val]) r778 marker778 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) result).mpr z3), noMore⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry result origin _prior => by
    have i3 : (@F.spec_object_can_put_5_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)) (Site.first (Site.rest (Site.inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_object_can_put_5") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val]) r778 marker778 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_can_put_5_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)) (Site.first (Site.rest (Site.inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3)))).mp (availableSlot ((readNode (k:="spec_object_can_put_5") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val]) r778 marker778 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_can_put_6_2 v4 v5) v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_can_put_6_2 v4 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_object_can_put_6") (xs:=[v4.val,v5.val]) r779 marker779))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_can_put_6_2 v4 v5) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 _v1 _v2 v3 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_can_put_2 v3 v4) v7) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_can_put_2 v3 v4) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_can_put") (xs:=[v3.val,v4.val]) r774 marker774))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_can_put_2 v3 v4) v7) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_put_2_6 v2 v3 v4 v5 v6 v7) v8) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_put_2_6 v2 v3 v4 v5 v6 v7) v8) := ⟨origin.1, (.inl ((node (k:="spec_object_put_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val]) r846 marker846 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_put_2_6 v2 v3 v4 v5 v6 v7) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry _result origin prior => by
    have i3 : (@F.spec_object_put_2_6 v3 v4 v5 v6 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_object_put_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r846 marker846 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))
    have p1 : Post base (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v8) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v8) := ⟨z3, (.inl (neutral (k:="spec_error_or_void") (xs:=[v7.val,(@F.native_error_type_0).val]) r721 marker721))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v8) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_object_put_2_6 v3 v4 v5 v6 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_object_put_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r846 marker846 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))
    have p1 : Post base (.spec v1 v2 (F.spec_object_get_own_prop_2 v4 v5) v9) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_object_get_own_prop_2 v4 v5) v9) := ⟨z3, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v4.val,v5.val]) r832 marker832))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_object_get_own_prop_2 v4 v5) v9) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_object_put_3_6 v3 v4 v5 v6 v7 v9) v8) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_put_3_6 v3 v4 v5 v6 v7 v9) v8) := ⟨z3, (.inl ((node (k:="spec_object_put_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v9.val]) r847 marker847 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_put_3_6 v3 v4 v5 v6 v7 v9) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_put_3_6 (@F.value_object_1 v3) v4 v5 v6 v7 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_object_put_3") (xs:=[(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val]) r847 marker847 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v4 v5 v9 v7) v10) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v4 v5 v9 v7) v10) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v4.val,v5.val,v9.val,v7.val]) r788 marker788))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v4 v5 v9 v7) v10) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_object_put_5_1 v10) v11) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_object_put_5_1 v10) v11) := ⟨z3, (.inl ((node (k:="spec_object_put_5") (xs:=[v10.val]) r849 marker849 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_object_put_5_1 v10) v11) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_object_put_3_6 (@F.value_prim_1 v3) v4 v5 v6 v7 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_3" [(@F.value_prim_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_object_put_3") (xs:=[(@F.value_prim_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val]) r847 marker847 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_3" [(@F.value_prim_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))
    have p1 : Post base (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9) := ⟨z3, (.inl (neutral (k:="spec_error_or_void") (xs:=[v7.val,(@F.native_error_type_0).val]) r721 marker721))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _v8 v9 v10 v11 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_put_3_6 v3 v4 v5 v6 v7 (@F.ret_2 .t_full_descriptor v1 v11)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v11 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_object_put_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val]) r847 marker847 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3))))))))
    have p2 : Post base (.spec v1 v2 (F.spec_object_get_prop_2 v4 v5) v9) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_object_get_prop_2 v4 v5) v9) := ⟨z3, (.inl (neutral (k:="spec_object_get_prop") (xs:=[v4.val,v5.val]) r835 marker835))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_object_get_prop_2 v4 v5) v9) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_object_put_4_6 v3 v4 v5 v6 v7 v9) v10) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_object_put_4_6 v3 v4 v5 v6 v7 v9) v10) := ⟨z3, (.inl ((node (k:="spec_object_put_4") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v9.val]) r848 marker848 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_object_put_4_6 v3 v4 v5 v6 v7 v9) v10) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 _v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _g1 _g2 _g3 entry _result origin prior => by
    have i3 : (@F.spec_object_put_4_6 v5 v6 v7 v8 v9 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10)) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_4" [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_object_put_4") (xs:=[v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val]) r848 marker848 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_4" [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] i3))))))))
    have p4 : Post base (.expr v1 v2 (F.spec_call_3 v4 v5 (F.sym47 v8 (F.nil_0))) v11) := firstChild prior
    have h4 : Entry base (.expr v1 v2 (F.spec_call_3 v4 v5 (F.sym47 v8 (F.nil_0))) v11) := ⟨z3, (.inl (neutral (k:="spec_call") (xs:=[v4.val,v5.val,(@F.sym47 .t_value v8 (@F.nil_0 .t_value)).val]) r543 marker543))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_call_3 v4 v5 (F.sym47 v8 (F.nil_0))) v11) := p4.2.2 h4
    have p5 : Post base (.expr v1 v2 (F.spec_object_put_5_1 v11) v12) := later prior
    have h5 : Entry base (.expr v1 v2 (F.spec_object_put_5_1 v11) v12) := ⟨z3, (.inl ((node (k:="spec_object_put_5") (xs:=[v11.val]) r849 marker849 p5.1.2.2).mpr ⟨fun _ => d4, trivial⟩))⟩
    have d5 : Return base (.expr v1 v2 (F.spec_object_put_5_1 v11) v12) := p5.2.2 h5
    exact ⟨d5, twoMore h4 h5⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _v9 v10 v11 v12 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_object_put_4_6 (@F.value_object_1 v4) v5 v6 v7 v8 (@F.dret_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 v3 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_object_put_4") (xs:=[(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val]) r848 marker848 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3))))))))
    have p3 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 v6 v10 v8) v11) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 v6 v10 v8) v11) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop") (xs:=[v5.val,v6.val,v10.val,v8.val]) r788 marker788))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 v6 v10 v8) v11) := p3.2.2 h3
    have p4 : Post base (.expr v1 v2 (F.spec_object_put_5_1 v11) v12) := later prior
    have h4 : Entry base (.expr v1 v2 (F.spec_object_put_5_1 v11) v12) := ⟨z3, (.inl ((node (k:="spec_object_put_5") (xs:=[v11.val]) r849 marker849 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_object_put_5_1 v11) v12) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _v9 v10 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_put_4_6 (@F.value_prim_1 v3) v5 v6 v7 v8 (@F.dret_2 v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.descriptor v1 v4 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_4" [(@F.value_prim_1 v3).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v4).val] i3)))))))).mp (availableSlot ((readNode (k:="spec_object_put_4") (xs:=[(@F.value_prim_1 v3).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v4).val]) r848 marker848 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_put_4" [(@F.value_prim_1 v3).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v4).val] i3))))))))
    have p2 : Post base (.expr v1 v2 (F.spec_error_or_void_2 v8 (F.native_error_type_0)) v10) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_error_or_void_2 v8 (F.native_error_type_0)) v10) := ⟨z3, (.inl (neutral (k:="spec_error_or_void") (xs:=[v8.val,(@F.native_error_type_0).val]) r721 marker721))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_error_or_void_2 v8 (F.native_error_type_0)) v10) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.spec_object_put_5_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.inputs "spec_object_put_5" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))).mp (availableSlot ((readNode (k:="spec_object_put_5") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r849 marker849 i3) origin.2).1 (Site.first (Site.inputs "spec_object_put_5" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))
    exact ⟨((Reach.outVoid v1 result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_prop_2 v2 v3) v4) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_prop_2 v2 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_prop") (xs:=[v2.val,v3.val]) r835 marker835))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_prop_2 v2 v3) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_has_prop_2_1 v4) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_has_prop_2_1 v4) v5) := ⟨origin.1, (.inl ((node (k:="spec_object_has_prop_2") (xs:=[v4.val]) r843 marker843 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_has_prop_2_1 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.spec_object_has_prop_2_1 (@F.ret_2 .t_full_descriptor v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.inputs "spec_object_has_prop_2" [(@F.ret_2 .t_full_descriptor v1 v3).val] i3))).mp (availableSlot ((readNode (k:="spec_object_has_prop_2") (xs:=[(@F.ret_2 .t_full_descriptor v1 v3).val]) r843 marker843 i3) origin.2).1 (Site.first (Site.inputs "spec_object_has_prop_2" [(@F.ret_2 .t_full_descriptor v1 v3).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v2.val,v3.val]) r832 marker832))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_delete_2_4 v2 v3 v4 v6) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_delete_2_4 v2 v3 v4 v6) v5) := ⟨origin.1, (.inl ((node (k:="spec_object_delete_2") (xs:=[v2.val,v3.val,v4.val,v6.val]) r827 marker827 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_delete_2_4 v2 v3 v4 v6) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 entry result origin _prior => by
    have i3 : (@F.spec_object_delete_2_4 v3 v4 v5 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_undef_0) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))))).mp (availableSlot ((readNode (k:="spec_object_delete_2") (xs:=[v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r827 marker827 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr z3), noMore⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 _g1 g2 entry result origin _prior => by
    have i3 : (@F.spec_object_delete_2_4 v3 v4 v5 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_some_1 v6) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] i3)))))).mp (availableSlot ((readNode (k:="spec_object_delete_2") (xs:=[v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val]) r827 marker827 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] i3))))))
    have z4 : Retains base v7.val := Reach.erase v1 v3 v4 v7 g2 z3
    exact ⟨((Reach.outState v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr z4), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_delete_2_4 v3 v4 v5 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.full_descriptor_some_1 v6) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] i3)))))).mp (availableSlot ((readNode (k:="spec_object_delete_2") (xs:=[v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val]) r827 marker827 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] i3))))))
    have p2 : Post base (.expr v1 v2 (F.spec_error_or_cst_3 v5 (F.native_error_type_0) (F.false_0)) v7) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_error_or_cst_3 v5 (F.native_error_type_0) (F.false_0)) v7) := ⟨z3, (.inl (neutral (k:="spec_error_or_cst") (xs:=[v5.val,(@F.native_error_type_0).val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val]) r720 marker720))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_error_or_cst_3 v5 (F.native_error_type_0) (F.false_0)) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  step

end JsProof.JSCert.Typed.Reach
