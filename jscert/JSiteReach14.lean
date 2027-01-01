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

theorem transferFamily14 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family14 cfg g xs) : Transfer base g xs :=
  Execution.Family14.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 _v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_default_value_2_3 v2 v4 (F.other_preftypes_1 v4)) v5) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_default_value_2_3 v2 v4 (F.other_preftypes_1 v4)) v5) := ⟨origin.1, (.inl (neutral (k:="spec_object_default_value_2") (xs:=[v2.val,v4.val,(@F.other_preftypes_1 v4).val]) r782 marker782))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_default_value_2_3 v2 v4 (F.other_preftypes_1 v4)) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_3_2 v2 v4)) v5) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_3_2 v2 v4)) v5) := ⟨origin.1, (.inl ((node (k:="spec_object_default_value_sub_1") (xs:=[v2.val,(@F.method_of_preftype_1 v3).val,(@F.spec_object_default_value_3_2 v2 v4).val]) r785 marker785 p1.1.2.2).mpr ⟨trivial, (neutral (k:="spec_object_default_value_3") (xs:=[v2.val,v4.val]) r783 marker783), trivial⟩))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_3_2 v2 v4)) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_4_0)) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_4_0)) v4) := ⟨origin.1, (.inl ((node (k:="spec_object_default_value_sub_1") (xs:=[v2.val,(@F.method_of_preftype_1 v3).val,(@F.spec_object_default_value_4_0).val]) r785 marker785 p1.1.2.2).mpr ⟨trivial, (neutral (k:="spec_object_default_value_4") (xs:=[]) r784 marker784), trivial⟩))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_default_value_sub_1_3 v2 (F.method_of_preftype_1 v3) (F.spec_object_default_value_4_0)) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.spec_object_default_value_sub_1_3 v3 v4 v5).val.ok = true := entry.2.2
    have p1 : Post base (.expr v1 v2 (F.spec_object_get_2 v3 v4) v0) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_get_2 v3 v4) v0) := ⟨origin.1, (.inl (neutral (k:="spec_object_get") (xs:=[v3.val,v4.val]) r828 marker828))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_get_2 v3 v4) v0) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_object_default_value_sub_2_3 v3 v0 v5) v6) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_default_value_sub_2_3 v3 v0 v5) v6) := ⟨origin.1, (.inl ((node (k:="spec_object_default_value_sub_2") (xs:=[v3.val,v0.val,v5.val]) r786 marker786 p2.1.2.2).mpr ⟨fun _ => d1, ((readNode (k:="spec_object_default_value_sub_1") (xs:=[v3.val,v4.val,v5.val]) r785 marker785 i3) origin.2).2.1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_default_value_sub_2_3 v3 v0 v5) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_default_value_sub_2_3 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (Site.first (Site.rest (Site.inputs "spec_object_default_value_sub_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v5.val] i3)))).mp (availableSlot ((readNode (k:="spec_object_default_value_sub_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v5.val]) r786 marker786 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_default_value_sub_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v5.val] i3))))
    have p2 : Post base (.expr v1 v2 v5 v6) := firstChild prior
    have h2 : Entry base (.expr v1 v2 v5 v6) := ⟨z3, (.inl ((readNode (k:="spec_object_default_value_sub_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v5.val]) r786 marker786 i3) origin.2).2.1)⟩
    have d2 : Return base (.expr v1 v2 v5 v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _v8 v9 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_object_default_value_sub_2_3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))) v6).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (Site.first (Site.rest (Site.inputs "spec_object_default_value_sub_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val,v6.val] i3)))).mp (availableSlot ((readNode (k:="spec_object_default_value_sub_2") (xs:=[v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val,v6.val]) r786 marker786 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "spec_object_default_value_sub_2" [v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val,v6.val] i3))))
    have p3 : Post base (.expr v1 v2 (F.spec_call_3 v3 v4 (F.nil_0)) v9) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_call_3 v3 v4 (F.nil_0)) v9) := ⟨z3, (.inl (neutral (k:="spec_call") (xs:=[v3.val,(@F.value_object_1 v4).val,(@F.nil_0 .t_value).val]) r543 marker543))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_call_3 v3 v4 (F.nil_0)) v9) := p3.2.2 h3
    have p4 : Post base (.expr v1 v2 (F.spec_object_default_value_sub_3_2 v9 v6) v7) := later prior
    have h4 : Entry base (.expr v1 v2 (F.spec_object_default_value_sub_3_2 v9 v6) v7) := ⟨z3, (.inl ((node (k:="spec_object_default_value_sub_3") (xs:=[v9.val,v6.val]) r787 marker787 p4.1.2.2).mpr ⟨fun _ => d3, ((readNode (k:="spec_object_default_value_sub_2") (xs:=[v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val,v6.val]) r786 marker786 i3) origin.2).2.1, trivial⟩))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_object_default_value_sub_3_2 v9 v6) v7) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 _v2 v3 v4 entry result origin _prior => by
    have i3 : (@F.spec_object_default_value_sub_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4)))) v3).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4))) (Site.first (Site.inputs "spec_object_default_value_sub_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4)))).val,v3.val] i3))).mp (availableSlot ((readNode (k:="spec_object_default_value_sub_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4)))).val,v3.val]) r787 marker787 i3) origin.2).1 (Site.first (Site.inputs "spec_object_default_value_sub_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4)))).val,v3.val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v4))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.spec_object_default_value_sub_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (Site.first (Site.inputs "spec_object_default_value_sub_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3))).mp (availableSlot ((readNode (k:="spec_object_default_value_sub_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r787 marker787 i3) origin.2).1 (Site.first (Site.inputs "spec_object_default_value_sub_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))
    have p1 : Post base (.expr v1 v2 v4 v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 v4 v5) := ⟨z3, (.inl ((readNode (k:="spec_object_default_value_sub_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r787 marker787 i3) origin.2).2.1)⟩
    have d1 : Return base (.expr v1 v2 v4 v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v7) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v2.val,v3.val]) r832 marker832))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v7) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_2_5 v2 v3 v4 v5 v7) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_2_5 v2 v3 v4 v5 v7) v6) := ⟨origin.1, (.inl ((node (k:="spec_object_define_own_prop_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v7.val]) r790 marker790 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_2_5 v2 v3 v4 v5 v7) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_2_5 v3 v4 v5 v6 (@F.ret_2 .t_full_descriptor v1 v7)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v7 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] i3))))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_2") (xs:=[v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val]) r790 marker790 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_2" [v3.val,v4.val,v5.val,v6.val,(@F.ret_2 .t_full_descriptor v1 v7).val] i3)))))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_3_6 v3 v4 v5 v6 v7 v8) v9) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_3_6 v3 v4 v5 v6 v7 v8) v9) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val]) r791 marker791))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_3_6 v3 v4 v5 v6 v7 v8) v9) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 _v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v5) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v5) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_reject") (xs:=[v5.val]) r823 marker823))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 _v1 v2 v3 _v4 _v5 v6 v7 _g1 g2 _entry result origin _prior => by
    have z3 : Retains base v7.val := Reach.write v0 v2 v3 v6 v7 g2 origin.1
    exact ⟨((Reach.outState v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr z3), noMore⟩)
  (fun v0 _v1 _v2 _v3 _v4 _v5 _v6 _v7 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_4") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r792 marker792))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_4_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 _v4 _v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 marker823))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_5") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r793 marker793))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_5_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_write") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r824 marker824))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _gextra1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_6a") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val]) r794 marker794))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_6a_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 _v4 _v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 marker823))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 v7 v8 v9 _g1 _g2 g3 _entry _result origin prior => by
    have z3 : Retains base v1.val := Reach.write v0 v3 v4 v6 v1 g3 origin.1
    have p4 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_write_5 v3 v4 v6 v7 v8) v9) := firstChild prior
    have h4 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_write_5 v3 v4 v6 v7 v8) v9) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_write") (xs:=[v3.val,v4.val,v6.val,v7.val,v8.val]) r824 marker824))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_write_5 v3 v4 v6 v7 v8) v9) := p4.2.2 h4
    exact ⟨d4, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_6b_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_6b_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_6b") (xs:=[v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val]) r795 marker795))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_6b_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 _v4 _v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 marker823))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_write") (xs:=[v2.val,v3.val,(@F.attributes_data_of_1 v4).val,v5.val,v6.val]) r824 marker824))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  step

theorem transferFamily15 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family15 cfg g xs) : Transfer base g xs :=
  Execution.Family15.rec (motive := fun g xs _ => Transfer base g xs)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_6c_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_6c_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_6c") (xs:=[v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val]) r796 marker796))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_6c_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 _v4 _v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 marker823))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_reject_1 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_write") (xs:=[v2.val,v3.val,(@F.attributes_accessor_of_1 v4).val,v5.val,v6.val]) r824 marker824))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_write_5 v2 v3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 v4 _v5 _v6 _v7 v8 _g1 g2 _entry result origin _prior => by
    have z3 : Retains base v1.val := Reach.write v0 v3 v4 v8 v1 g2 origin.1
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_error_or_cst_3 v2 (F.native_error_type_0) (F.false_0)) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_error_or_cst_3 v2 (F.native_error_type_0) (F.false_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error_or_cst") (xs:=[v2.val,(@F.native_error_type_0).val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val]) r720 marker720))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_error_or_cst_3 v2 (F.native_error_type_0) (F.false_0)) v3) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 (F.lit27)) v7) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 (F.lit27)) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_get_own_prop") (xs:=[v2.val,(@F.lit27).val]) r832 marker832))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 (F.lit27)) v7) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_2_5 v2 v4 v3 v5 v7) v6) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_2_5 v2 v4 v3 v5 v7) v6) := ⟨origin.1, (.inl ((node (k:="spec_object_define_own_prop_array_2") (xs:=[v2.val,v4.val,v3.val,v5.val,v7.val]) r797 marker797 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_2_5 v2 v4 v3 v5 v7) v6) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_2_5 v3 v5 v4 v6 (@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.specret v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_2") (xs:=[v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val]) r797 marker797 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_2" [v3.val,v5.val,v4.val,v6.val,(@F.specret_val_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_array_2_1_6 v3 v5 v4 v6 v8 v9) v7) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_array_2_1_6 v3 v5 v4 v6 v8 v9) v7) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_array_2_1") (xs:=[v3.val,v5.val,v4.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r798 marker798))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_array_2_1_6 v3 v5 v4 v6 v8 v9) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _v7 v8 v9 v10 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_to_uint32_1 v6) v8) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_uint32_1 v6) v8) := ⟨origin.1, (.inl (neutral (k:="spec_to_uint32") (xs:=[v6.val]) r901 marker901))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_uint32_1 v6) v8) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_3_4_6 v2 v4 v3 v5 v10 v8) v9) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_3_4_6 v2 v4 v3 v5 v10 v8) v9) := ⟨origin.1, (.inl ((node (k:="spec_object_define_own_prop_array_branch_3_4") (xs:=[v2.val,v4.val,v3.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v8.val]) r819 marker819 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_3_4_6 v2 v4 v3 v5 v10 v8) v9) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3_5 v2 v3 v4 v7 v5) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3_5 v2 v3 v4 v7 v5) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_array_3") (xs:=[v2.val,v3.val,v4.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v5.val]) r799 marker799))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3_5 v2 v3 v4 v7 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 v8 v6) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 v8 v6) v7) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_array_branch_4_5") (xs:=[v2.val,v3.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v6.val]) r820 marker820))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_6 v2 v3 v4 v5 v8 v6) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_to_uint32_1 v3) v9) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_to_uint32_1 v3) v9) := ⟨origin.1, (.inl (neutral (k:="spec_to_uint32") (xs:=[(@F.value_prim_1 (@F.prim_string_1 v3)).val]) r901 marker901))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_to_uint32_1 v3) v9) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_a_7 v2 v3 v9 v4 v5 v7 v6) v8) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_a_7 v2 v3 v9 v4 v5 v7 v6) v8) := ⟨origin.1, (.inl ((node (k:="spec_object_define_own_prop_array_branch_4_5_a") (xs:=[v2.val,v3.val,v9.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v6.val]) r821 marker821 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_branch_4_5_a_7 v2 v3 v9 v4 v5 v7 v6) v8) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_branch_4_5_a_7 v3 v4 (@F.ret_2 .t_int v1 v5) v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)) v9).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_branch_4_5_a") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val]) r821 marker821 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_branch_4_5_a" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v6) := ⟨z3, (.inl (neutral (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v5))).val]) r898 marker898))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_to_string_1 (F.JsNumber_of_int_1 v5)) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 v6 v7 v8 v10 v9) v11) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 v6 v7 v8 v10 v9) v11) := ⟨z3, (.inl ((node (k:="spec_object_define_own_prop_array_branch_4_5_b") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v10)).val,v9.val]) r822 marker822 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 v6 v7 v8 v10 v9) v11) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))) v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) v10).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_branch_4_5_b") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val]) r822 marker822 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_array_4a_6 v3 v4 v7 v8 v9 v10) v11) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_array_4a_6 v3 v4 v7 v8 v9 v10) v11) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_array_4a") (xs:=[v3.val,v4.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val]) r815 marker815))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_array_4a_6 v3 v4 v7 v8 v9 v10) v11) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_branch_4_5_b_8 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))) v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) v10).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6)))) (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3)))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_branch_4_5_b") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val]) r822 marker822 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_branch_4_5_b" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v6))))).val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,v10.val] i3))))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_array_5_4 v3 v4 v7 v8) v11) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_array_5_4 v3 v4 v7 v8) v11) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_array_5") (xs:=[v3.val,v4.val,v7.val,v8.val]) r818 marker818))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_array_5_4 v3 v4 v7 v8) v11) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_to_uint32_1 v3) v8) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_to_uint32_1 v3) v8) := ⟨origin.1, (.inl (neutral (k:="spec_to_uint32") (xs:=[(@F.value_prim_1 (@F.prim_string_1 v3)).val]) r901 marker901))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_to_uint32_1 v3) v8) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_4b_7 v2 v3 v8 v4 v5 v6 v7) v9) := later prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_4b_7 v2 v3 v8 v4 v5 v6 v7) v9) := ⟨origin.1, (.inl ((node (k:="spec_object_define_own_prop_array_4b") (xs:=[v2.val,v3.val,v8.val,v4.val,v5.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v6)).val,v7.val]) r816 marker816 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_4b_7 v2 v3 v8 v4 v5 v6 v7) v9) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_4b_7 v3 v4 (@F.ret_2 .t_int v1 v5) v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_4b") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r816 marker816 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v7) v10) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v7) v10) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_reject") (xs:=[v7.val]) r823 marker823))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v7) v10) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 _g1 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_4b_7 v3 v4 (@F.ret_2 .t_int v1 v5) v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_4b") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r816 marker816 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_4b" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 v4 v6 (F.false_0)) v10) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 v4 v6 (F.false_0)) v10) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v3.val,v4.val,v6.val,(@F.false_0).val]) r789 marker789))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 v4 v6 (F.false_0)) v10) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_array_4c_7 v3 v5 v6 v7 v9 v8 v10) v11) := later prior
    have h3 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_array_4c_7 v3 v5 v6 v7 v9 v8 v10) v11) := ⟨z3, (.inl ((node (k:="spec_object_define_own_prop_array_4c") (xs:=[v3.val,v5.val,v6.val,v7.val,v9.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v10.val]) r817 marker817 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_array_4c_7 v3 v5 v6 v7 v9 v8 v10) v11) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_4c") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r817 marker817 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v6) v9) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v6) v9) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_reject") (xs:=[v6.val]) r823 marker823))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_reject_1 v6) v9) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v7 v8 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_4c") (xs:=[v3.val,v4.val,v5.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r817 marker817 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v7.val,v8.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v9)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))
    have p3 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 (F.lit27) v6 (F.false_0)) v10) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 (F.lit27) v6 (F.false_0)) v10) := ⟨z3, (.inl (neutral (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v3.val,(@F.lit27).val,v6.val,(@F.false_0).val]) r789 marker789))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v3 (F.lit27) v6 (F.false_0)) v10) := p3.2.2 h3
    exact ⟨d3, oneMore h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 v8 _g1 entry result origin _prior => by
    have i3 : (@F.spec_object_define_own_prop_array_4c_7 v3 v4 v5 v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_4c") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r817 marker817 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_4c" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 v3 v4 v5) v6) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 v3 v4 v5) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,v3.val,v4.val,v5.val]) r789 marker789))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 v3 v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _v5 v6 _v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 v4) v6) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 v4) v6) := ⟨origin.1, (.inl (neutral (k:="spec_object_define_own_prop_1") (xs:=[(@F.builtin_define_own_prop_default_0).val,v2.val,(@F.lit27).val,v3.val,v4.val]) r789 marker789))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_1_5 (F.builtin_define_own_prop_default_0) v2 (F.lit27) v3 v4) v6) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_to_uint32_1 v3) v4) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_to_uint32_1 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_uint32") (xs:=[v3.val]) r901 marker901))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_to_uint32_1 v3) v4) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.spec_object_define_own_prop_array_3c_7 v2 v3 v4 v5 v6 v7 v8) v9) := later prior
    have h3 : Entry base (.expr v0 v1 (F.spec_object_define_own_prop_array_3c_7 v2 v3 v4 v5 v6 v7 v8) v9) := ⟨origin.1, (.inl ((node (k:="spec_object_define_own_prop_array_3c") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v7)).val,v8.val]) r800 marker800 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.spec_object_define_own_prop_array_3c_7 v2 v3 v4 v5 v6 v7 v8) v9) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 entry _result origin prior => by
    have i3 : (@F.spec_object_define_own_prop_array_3c_7 v3 v4 (@F.ret_2 .t_int v1 v5) v6 v7 (@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)) v9).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3))))).mp (availableSlot ((readNode (k:="spec_object_define_own_prop_array_3c") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r800 marker800 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "spec_object_define_own_prop_array_3c" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.spec_to_number_1 v4) v11) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_to_number_1 v4) v11) := ⟨z3, (.inl (neutral (k:="spec_to_number") (xs:=[v4.val]) r891 marker891))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_to_number_1 v4) v11) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.spec_object_define_own_prop_array_3d_e_7 v3 v11 v5 v6 v7 v8 v9) v10) := later prior
    have h2 : Entry base (.expr v1 v2 (F.spec_object_define_own_prop_array_3d_e_7 v3 v11 v5 v6 v7 v8 v9) v10) := ⟨z3, (.inl ((node (k:="spec_object_define_own_prop_array_3d_e") (xs:=[v3.val,v11.val,v5.val,v6.val,v7.val,(@F.descriptor_of_attributes_1 (@F.attributes_data_of_1 v8)).val,v9.val]) r801 marker801 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.spec_object_define_own_prop_array_3d_e_7 v3 v11 v5 v6 v7 v8 v9) v10) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

end JsProof.JSCert.Typed.Reach
