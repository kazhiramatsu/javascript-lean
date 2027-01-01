import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily12 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family12 cfg g xs) : Transfer g xs :=
  Execution.Family12.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z3 : FreeList [(@F.value_object_1 v2).val] := projected (k:="spec_to_object") (xs:=[(@F.value_object_1 v2).val]) r894 (@total_spec_to_object_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2 before.2.2
    have z4 : Free (@F.resvalue_value_1 (@F.value_object_1 v2)).val := @make_resvalue_value_1 (@F.value_object_1 v2) z3.1
    have z5 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) z4
    have z6 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) before.1 z5
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v2)) (@total_resvalue_value_1 (@F.value_object_1 v2) (@total_value_object_1 v2 (Witness.total v2 rfl)).2).2).2).2, z6⟩, noMore⟩)
  (fun v0 v1 _v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.out_void_1 v0).val := @make_out_void_1 v0 before.1
    exact ⟨⟨(@total_out_void_1 v0 i1).2, z4⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_object_get") (xs:=[v2.val,v3.val]) r828 i3 before.2.2
    have z4 : Free v4.val := objectMethod (@F.object_get__0) v0 v2 v4 g1 before.1
    have z5 : Free (@F.value_object_1 v2).val := @make_value_object_1 v2 z3.1
    have z6 : Free (@F.spec_object_get_1_4 v4 (@F.value_object_1 v2) v2 v3).val := assembled (k:="spec_object_get_1") (xs:=[v4.val,(@F.value_object_1 v2).val,v2.val,v3.val]) r829 ⟨z4, z5, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_get_1_4 v4 v2 v2 v3) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_get__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_get_1_4 v4 (@F.value_object_1 v2) v2 v3 (Witness.total v4 rfl) (@total_value_object_1 v2 (Witness.total v2 rfl)).2 (Witness.total v2 rfl) (first (rest (inputs "spec_object_get" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z9 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val] := projected (k:="spec_object_put") (xs:=[v2.val,v3.val,v4.val,v5.val]) r844 i3 before.2.2
    have z4 : Free v6.val := objectMethod (@F.object_put__0) v0 v2 v6 g1 before.1
    have z5 : Free (@F.value_object_1 v2).val := @make_value_object_1 v2 z3.1
    have z6 : Free (@F.spec_object_put_1_6 v6 (@F.value_object_1 v2) v2 v3 v4 v5).val := assembled (k:="spec_object_put_1") (xs:=[v6.val,(@F.value_object_1 v2).val,v2.val,v3.val,v4.val,v5.val]) r845 ⟨z4, z5, z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_put_1_6 v6 v2 v2 v3 v4 v5) v7) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_put__0).val,v0.val,v2.val,v6.val] (positive g1)))), i2, (@total_spec_object_put_1_6 v6 (@F.value_object_1 v2) v2 v3 v4 v5 (Witness.total v6 rfl) (@total_value_object_1 v2 (Witness.total v2 rfl)).2 (Witness.total v2 rfl) (first (rest (inputs "spec_object_put" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_object_put" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_object_put" [v2.val,v3.val,v4.val,v5.val] i3)))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z9 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_can_put_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_object_can_put") (xs:=[v2.val,v3.val]) r774 i3 before.2.2
    have z4 : Free v4.val := objectMethod (@F.object_can_put__0) v0 v2 v4 g1 before.1
    have z5 : Free (@F.spec_object_can_put_1_3 v4 v2 v3).val := assembled (k:="spec_object_can_put_1") (xs:=[v4.val,v2.val,v3.val]) r775 ⟨z4, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_can_put_1_3 v4 v2 v3) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_can_put__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_can_put_1_3 v4 v2 v3 (Witness.total v4 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_can_put" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z8 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_has_prop_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_object_has_prop") (xs:=[v2.val,v3.val]) r841 i3 before.2.2
    have z4 : Free v4.val := objectMethod (@F.object_has_prop__0) v0 v2 v4 g1 before.1
    have z5 : Free (@F.spec_object_has_prop_1_3 v4 v2 v3).val := assembled (k:="spec_object_has_prop_1") (xs:=[v4.val,v2.val,v3.val]) r842 ⟨z4, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_has_prop_1_3 v4 v2 v3) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_has_prop__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_has_prop_1_3 v4 v2 v3 (Witness.total v4 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_has_prop" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z8 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_delete_3 v2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="spec_object_delete") (xs:=[v2.val,v3.val,v4.val]) r825 i3 before.2.2
    have z4 : Free v5.val := objectMethod (@F.object_delete__0) v0 v2 v5 g1 before.1
    have z5 : Free (@F.spec_object_delete_1_4 v5 v2 v3 v4).val := assembled (k:="spec_object_delete_1") (xs:=[v5.val,v2.val,v3.val,v4.val]) r826 ⟨z4, z3.1, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_delete_1_4 v5 v2 v3 v4) v6) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_delete__0).val,v0.val,v2.val,v5.val] (positive g1)))), i2, (@total_spec_object_delete_1_4 v5 v2 v3 v4 (Witness.total v5 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_delete" [v2.val,v3.val,v4.val] i3))) (first (rest (rest (inputs "spec_object_delete" [v2.val,v3.val,v4.val] i3))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z8 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_object_default_value") (xs:=[v2.val,v3.val]) r780 (@total_spec_object_default_value_2 v2 v3 (Witness.total v2 rfl) (Witness.total v3 rfl)).2 before.2.2
    have z4 : Free v4.val := objectMethod (@F.object_default_value__0) v0 v2 v4 g1 before.1
    have z5 : Free (@F.spec_object_default_value_1_3 v4 v2 v3).val := assembled (k:="spec_object_default_value_1") (xs:=[v4.val,v2.val,v3.val]) r781 ⟨z4, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_default_value_1_3 v4 v2 v3) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_default_value__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_default_value_1_3 v4 v2 v3 (Witness.total v4 rfl) (Witness.total v2 rfl) (Witness.total v3 rfl)).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z8 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_define_own_prop_4 v2 v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val,v5.val] := projected (k:="spec_object_define_own_prop") (xs:=[v2.val,v3.val,v4.val,v5.val]) r788 i3 before.2.2
    have z4 : Free v6.val := objectMethod (@F.object_define_own_prop__0) v0 v2 v6 g1 before.1
    have z5 : Free (@F.spec_object_define_own_prop_1_5 v6 v2 v3 v4 v5).val := assembled (k:="spec_object_define_own_prop_1") (xs:=[v6.val,v2.val,v3.val,v4.val,v5.val]) r789 ⟨z4, z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_1_5 v6 v2 v3 v4 v5) v7) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_define_own_prop__0).val,v0.val,v2.val,v6.val] (positive g1)))), i2, (@total_spec_object_define_own_prop_1_5 v6 v2 v3 v4 v5 (Witness.total v6 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_define_own_prop" [v2.val,v3.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_object_define_own_prop" [v2.val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_object_define_own_prop" [v2.val,v3.val,v4.val,v5.val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z8 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_has_instance_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_object_has_instance") (xs:=[v2.val,v3.val]) r839 i3 before.2.2
    have z4 : Free (@F.Some_1 .t_builtin_has_instance v4).val := objectMethod (@F.object_has_instance__0) v0 v2 (@F.Some_1 .t_builtin_has_instance v4) g1 before.1
    have z5 : FreeList [v4.val] := projected (k:="Some") (xs:=[v4.val]) r70 (@total_Some_1 .t_builtin_has_instance v4 (Witness.total v4 rfl)).2 z4
    have z6 : Free (@F.spec_object_has_instance_1_3 v4 v2 v3).val := assembled (k:="spec_object_has_instance_1") (xs:=[v4.val,v2.val,v3.val]) r840 ⟨z5.1, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_has_instance_1_3 v4 v2 v3) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_has_instance__0).val,v0.val,v2.val,(@F.Some_1 .t_builtin_has_instance v4).val] (positive g1)))), i2, (@total_spec_object_has_instance_1_3 v4 v2 v3 (Witness.total v4 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_object_has_instance" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z9 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_3 v2 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v4.val,v5.val] := projected (k:="spec_call") (xs:=[v2.val,v4.val,v5.val]) r543 i3 before.2.2
    have z4 : Free (@F.Some_1 .t_call v3).val := objectMethod (@F.object_call__0) v0 v2 (@F.Some_1 .t_call v3) g1 before.1
    have z5 : FreeList [v3.val] := projected (k:="Some") (xs:=[v3.val]) r70 (@total_Some_1 .t_call v3 (Witness.total v3 rfl)).2 z4
    have z6 : Free (@F.spec_call_1_4 v3 v2 v4 v5).val := assembled (k:="spec_call_1") (xs:=[v3.val,v2.val,v4.val,v5.val]) r544 ⟨z5.1, z3.1, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_1_4 v3 v2 v4 v5) v6) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_call__0).val,v0.val,v2.val,(@F.Some_1 .t_call v3).val] (positive g1)))), i2, (@total_spec_call_1_4 v3 v2 v4 v5 (Witness.total v3 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_call" [v2.val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_call" [v2.val,v4.val,v5.val] i3))))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z9 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_2 v2 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v4.val] := projected (k:="spec_construct") (xs:=[v2.val,v4.val]) r658 i3 before.2.2
    have z4 : Free (@F.Some_1 .t_construct v3).val := objectMethod (@F.object_construct__0) v0 v2 (@F.Some_1 .t_construct v3) g1 before.1
    have z5 : FreeList [v3.val] := projected (k:="Some") (xs:=[v3.val]) r70 (@total_Some_1 .t_construct v3 (Witness.total v3 rfl)).2 z4
    have z6 : Free (@F.spec_construct_1_3 v3 v2 v4).val := assembled (k:="spec_construct_1") (xs:=[v3.val,v2.val,v4.val]) r659 ⟨z5.1, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_construct_1_3 v3 v2 v4) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_construct__0).val,v0.val,v2.val,(@F.Some_1 .t_construct v3).val] (positive g1)))), i2, (@total_spec_construct_1_3 v3 v2 v4 (Witness.total v3 rfl) (Witness.total v2 rfl) (first (rest (inputs "spec_construct" [v2.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z9 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_1_4 (@F.call_prealloc_1 v2) v3 v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.call_prealloc_1 v2).val,v3.val,v4.val,v5.val] := projected (k:="spec_call_1") (xs:=[(@F.call_prealloc_1 v2).val,v3.val,v4.val,v5.val]) r544 i3 before.2.2
    have z4 : FreeList [v2.val] := projected (k:="call_prealloc") (xs:=[v2.val]) r141 (@total_call_prealloc_1 v2 (Witness.total v2 rfl)).2 z3.1
    have z5 : Free (@F.spec_call_prealloc_3 v2 v4 v5).val := assembled (k:="spec_call_prealloc") (xs:=[v2.val,v4.val,v5.val]) r655 ⟨z4.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_call_prealloc_3 v2 v4 v5) v6) := ⟨⟨i1, i2, (@total_spec_call_prealloc_3 v2 v4 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_call_1" [(@F.call_prealloc_1 v2).val,v3.val,v4.val,v5.val] i3)))) (first (rest (rest (rest (inputs "spec_call_1" [(@F.call_prealloc_1 v2).val,v3.val,v4.val,v5.val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_1_3 (@F.construct_prealloc_1 v2) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.construct_prealloc_1 v2).val,v3.val,v4.val] := projected (k:="spec_construct_1") (xs:=[(@F.construct_prealloc_1 v2).val,v3.val,v4.val]) r659 i3 before.2.2
    have z4 : FreeList [v2.val] := projected (k:="construct_prealloc") (xs:=[v2.val]) r148 (@total_construct_prealloc_1 v2 (Witness.total v2 rfl)).2 z3.1
    have z5 : Free (@F.spec_construct_prealloc_2 v2 v4).val := assembled (k:="spec_construct_prealloc") (xs:=[v2.val,v4.val]) r666 ⟨z4.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_construct_prealloc_2 v2 v4) v5) := ⟨⟨i1, i2, (@total_spec_construct_prealloc_2 v2 v4 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_construct_1" [(@F.construct_prealloc_1 v2).val,v3.val,v4.val] i3))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_1_4 (@F.builtin_get_default_0) v2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_get_default_0).val,v2.val,v3.val,v4.val] := projected (k:="spec_object_get_1") (xs:=[(@F.builtin_get_default_0).val,v2.val,v3.val,v4.val]) r829 i3 before.2.2
    have z4 : Free (@F.spec_object_get_prop_2 v3 v4).val := assembled (k:="spec_object_get_prop") (xs:=[v3.val,v4.val]) r835 ⟨z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_prop_2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_object_get_prop_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (rest (inputs "spec_object_get_1" [(@F.builtin_get_default_0).val,v2.val,v3.val,v4.val] i3)))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_object_get_2_2 v2 v5).val := assembled (k:="spec_object_get_2") (xs:=[v2.val,v5.val]) r830 ⟨z3.2.1, z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_get_2_2 v2 v5) v6) := ⟨⟨i1, i2, (@total_spec_object_get_2_2 v2 v5 (first (rest (inputs "spec_object_get_1" [(@F.builtin_get_default_0).val,v2.val,v3.val,v4.val] i3))) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z11 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] := projected (k:="spec_object_get_2") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val]) r830 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_undef_0).val] := @expose_dret_2 v1 (@F.full_descriptor_undef_0) (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] i3))) z3.2.1
    have z5 : Free (@F.undef_0).val := bounded_prim (@F.undef_0) (@total_undef_0).2
    have z6 : Free (@F.value_prim_1 (@F.undef_0)).val := @make_value_prim_1 (@F.undef_0) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) z7
    have z9 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) z4.1 z8
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) (first (inputs "dret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, z9⟩, noMore⟩)
  (fun _v0 v1 _v2 v3 v4 v5 g1 entry before _prior => by
    have i3 : (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] := projected (k:="spec_object_get_2") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val]) r830 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)) (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.attributes_data_of_1 v4).val] := @expose_full_descriptor_some_1 (@F.attributes_data_of_1 v4) (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3)))))) z4.2.1
    have z6 : FreeList [v4.val] := @expose_attributes_data_of_1 v4 (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3)))))))) z5.1
    have z7 : Free (@F.attributes_data_value_1 v4).val := @make_attributes_data_value_1 v4 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v4 (Stored.dataFits v4 (first (inputs "attributes_data_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3))))))))))); exact (@total_attributes_data_value_1 v4 (first (inputs "attributes_data_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3)))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2) z6.1
    have z8 : Free v5.val := moved g1 z7
    have z9 : Free (@F.resvalue_value_1 v5).val := @make_resvalue_value_1 v5 z8
    have z10 : Free (@F.res_normal_1 (@F.resvalue_value_1 v5)).val := @make_res_normal_1 (@F.resvalue_value_1 v5) z9
    have z11 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) z4.1 z10
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 v5) (@total_resvalue_value_1 v5 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v4 (Stored.dataFits v4 (first (inputs "attributes_data_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3))))))))))); exact (@total_attributes_data_value_1 v4 (first (inputs "attributes_data_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3)))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2))).2).2).2, z11⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_2_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] := projected (k:="spec_object_get_2") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val]) r830 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)) (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3))) z3.2.1
    have z6 : Free (@F.attributes_accessor_get_1 v4).val := @make_attributes_accessor_get_1 v4 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeAccess v4 (Stored.accessorFits v4 (first (inputs "attributes_accessor_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_accessor_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3))))))))))); exact (@total_attributes_accessor_get_1 v4 (first (inputs "attributes_accessor_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_accessor_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3)))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2)
    have z7 : Free (@F.spec_object_get_3_2 v3 (@F.attributes_accessor_get_1 v4)).val := assembled (k:="spec_object_get_3") (xs:=[v3.val,(@F.attributes_accessor_get_1 v4).val]) r831 ⟨z3.1, z6, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_3_2 v3 (F.attributes_accessor_get_1 v4)) v5) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3))))), i2, (@total_spec_object_get_3_2 v3 (@F.attributes_accessor_get_1 v4) (first (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3)) (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeAccess v4 (Stored.accessorFits v4 (first (inputs "attributes_accessor_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_accessor_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3))))))))))); exact (@total_attributes_accessor_get_1 v4 (first (inputs "attributes_accessor_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_accessor_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_get_2" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3)))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2)).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z10 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z10⟩, oneMore h1⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_object_get_3_2 v2 (@F.value_prim_1 (@F.undef_0))).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.value_prim_1 (@F.undef_0)).val] := projected (k:="spec_object_get_3") (xs:=[v2.val,(@F.value_prim_1 (@F.undef_0)).val]) r831 i3 before.2.2
    have z5 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) z3.2.1
    have z6 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) z5
    have z7 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) before.1 z6
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_3_2 v2 (@F.value_object_1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.value_object_1 v3).val] := projected (k:="spec_object_get_3") (xs:=[v2.val,(@F.value_object_1 v3).val]) r831 i3 before.2.2
    have z4 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z5 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z6 : Free (@F.spec_call_3 v3 v2 (@F.nil_0 .t_value)).val := assembled (k:="spec_call") (xs:=[v3.val,v2.val,(@F.nil_0 .t_value).val]) r543 ⟨z4, z3.1, z5, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_call_3 v3 v2 (F.nil_0)) v4) := ⟨⟨i1, i2, (@total_spec_call_3 v3 v2 (@F.nil_0 .t_value) (Witness.total v3 rfl) (first (inputs "spec_object_get_3" [v2.val,(@F.value_object_1 v3).val] i3)) (@total_nil_0 .t_value).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_can_put_1_3 (@F.builtin_can_put_default_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_can_put_default_0).val,v2.val,v3.val] := projected (k:="spec_object_can_put_1") (xs:=[(@F.builtin_can_put_default_0).val,v2.val,v3.val]) r775 i3 before.2.2
    have z4 : Free (@F.spec_object_get_own_prop_2 v2 v3).val := assembled (k:="spec_object_get_own_prop") (xs:=[v2.val,v3.val]) r832 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v5) := ⟨⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_can_put_1" [(@F.builtin_can_put_default_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_object_can_put_2_3 v2 v3 v5).val := assembled (k:="spec_object_can_put_2") (xs:=[v2.val,v3.val,v5.val]) r776 ⟨z3.2.1, z3.2.2.1, z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_can_put_2_3 v2 v3 v5) v4) := ⟨⟨i1, i2, (@total_spec_object_can_put_2_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_can_put_1" [(@F.builtin_can_put_default_0).val,v2.val,v3.val] i3)))) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z11 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 g1 entry before _prior => by
    have i3 : (@F.spec_object_can_put_2_3 v3 v4 (@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5))).val] := projected (k:="spec_object_can_put_2") (xs:=[v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5))).val]) r776 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5)).val] := @expose_dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5)) (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5))).val] i3)))) z3.2.2.1
    have z10 : Free (@F.prim_bool_1 v6).val := bounded_prim (@F.prim_bool_1 v6) (@total_prim_bool_1 v6 (transfer g1 (alternatives ((F.attributes_accessor_set_1 v5) = (F.undef_0)) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2
    have z11 : Free (@F.value_prim_1 (@F.prim_bool_1 v6)).val := @make_value_prim_1 (@F.prim_bool_1 v6) z10
    have z12 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)) z11
    have z13 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))) z12
    have z14 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) z4.1 z13
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) (first (inputs "dret" [v0.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5)).val] (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v5))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)) (@total_value_prim_1 (@F.prim_bool_1 v6) (@total_prim_bool_1 v6 (transfer g1 (alternatives ((F.attributes_accessor_set_1 v5) = (F.undef_0)) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2).2).2).2).2, z14⟩, noMore⟩)
  (fun v0 _v1 _v2 v3 v4 v5 v6 g1 entry before _prior => by
    have i3 : (@F.spec_object_can_put_2_3 v3 v4 (@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] := projected (k:="spec_object_can_put_2") (xs:=[v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val]) r776 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)).val] := @expose_dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)) (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] i3)))) z3.2.2.1
    have z9 : Free (@F.prim_bool_1 v6).val := bounded_prim (@F.prim_bool_1 v6) (@total_prim_bool_1 v6 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v5 (Stored.dataFits v5 (first (inputs "attributes_data_of" [v5.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v5).val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)).val] (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] i3)))))))))))); exact (@total_attributes_data_writable_1 v5 (first (inputs "attributes_data_of" [v5.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v5).val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)).val] (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] i3))))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2))).2
    have z10 : Free (@F.value_prim_1 (@F.prim_bool_1 v6)).val := @make_value_prim_1 (@F.prim_bool_1 v6) z9
    have z11 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)) z10
    have z12 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))) z11
    have z13 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) z4.1 z12
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)))) (first (inputs "dret" [v0.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)).val] (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] i3)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v6)) (@total_value_prim_1 (@F.prim_bool_1 v6) (@total_prim_bool_1 v6 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v5 (Stored.dataFits v5 (first (inputs "attributes_data_of" [v5.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v5).val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)).val] (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] i3)))))))))))); exact (@total_attributes_data_writable_1 v5 (first (inputs "attributes_data_of" [v5.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v5).val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5)).val] (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.dret_2 v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v5))).val] i3))))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2))).2).2).2).2).2, z13⟩, noMore⟩)
  step

theorem transferFamily13 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family13 cfg g xs) : Transfer g xs :=
  Execution.Family13.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_can_put_2_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] := projected (k:="spec_object_can_put_2") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r776 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_undef_0).val] := @expose_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) (first (rest (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))) z3.2.2.1
    have z5 : Free v6.val := objectProto v1 v3 v6 g1 z4.1
    have z6 : Free (@F.spec_object_can_put_4_3 v3 v4 v6).val := assembled (k:="spec_object_can_put_4") (xs:=[v3.val,v4.val,v6.val]) r777 ⟨z3.1, z3.2.1, z5, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_can_put_4_3 v3 v4 v6) v5) := ⟨⟨(first (inputs "object_proto" [v1.val,v3.val,v6.val] (positive g1))), i2, (@total_spec_object_can_put_4_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_object_can_put_2" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))) (first (rest (rest (inputs "object_proto" [v1.val,v3.val,v6.val] (positive g1)))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z9 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 _v1 v2 _v3 v4 g1 _entry before _prior => by
    have z5 : Free (@F.prim_bool_1 v4).val := bounded_prim (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v4.val] (positive g1)))))).2
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 v4)).val := @make_value_prim_1 (@F.prim_bool_1 v4) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (inputs "object_extensible" [v0.val,v2.val,v4.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (first (rest (rest (inputs "object_extensible" [v0.val,v2.val,v4.val] (positive g1)))))).2).2).2).2).2, z9⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_can_put_4_3 v2 v3 (@F.value_object_1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.value_object_1 v4).val] := projected (k:="spec_object_can_put_4") (xs:=[v2.val,v3.val,(@F.value_object_1 v4).val]) r777 i3 before.2.2
    have z4 : Free v4.val := bounded_object_loc v4 (Witness.total v4 rfl)
    have z5 : Free (@F.spec_object_get_prop_2 v4 v3).val := assembled (k:="spec_object_get_prop") (xs:=[v4.val,v3.val]) r835 ⟨z4, z3.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_prop_2 v4 v3) v5) := ⟨⟨i1, i2, (@total_spec_object_get_prop_2 v4 v3 (Witness.total v4 rfl) (first (rest (inputs "spec_object_can_put_4" [v2.val,v3.val,(@F.value_object_1 v4).val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_object_can_put_5_2 v2 v5).val := assembled (k:="spec_object_can_put_5") (xs:=[v2.val,v5.val]) r778 ⟨z3.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_can_put_5_2 v2 v5) v6) := ⟨⟨i1, i2, (@total_spec_object_can_put_5_2 v2 v5 (Witness.total v2 rfl) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 g1 entry before _prior => by
    have i3 : (@F.spec_object_can_put_5_2 v3 (@F.dret_2 v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] := projected (k:="spec_object_can_put_5") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val]) r778 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_undef_0).val] := @expose_dret_2 v1 (@F.full_descriptor_undef_0) (first (rest (inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_undef_0)).val] i3))) z3.2.1
    have z5 : Free (@F.prim_bool_1 v4).val := bounded_prim (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (first (rest (rest (inputs "object_extensible" [v1.val,v3.val,v4.val] (positive g1)))))).2
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 v4)).val := @make_value_prim_1 (@F.prim_bool_1 v4) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) z7
    have z9 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) z4.1 z8
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (inputs "object_extensible" [v1.val,v3.val,v4.val] (positive g1))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (first (rest (rest (inputs "object_extensible" [v1.val,v3.val,v4.val] (positive g1)))))).2).2).2).2).2, z9⟩, noMore⟩)
  (fun _v0 v1 _v2 v3 v4 v5 g1 entry before _prior => by
    have i3 : (@F.spec_object_can_put_5_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] := projected (k:="spec_object_can_put_5") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val]) r778 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)) (first (rest (inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3))) z3.2.1
    have z10 : Free (@F.prim_bool_1 v5).val := bounded_prim (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 (transfer g1 (alternatives ((F.attributes_accessor_set_1 v4) = (F.undef_0)) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2
    have z11 : Free (@F.value_prim_1 (@F.prim_bool_1 v5)).val := @make_value_prim_1 (@F.prim_bool_1 v5) z10
    have z12 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) z11
    have z13 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) z12
    have z14 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) z4.1 z13
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)))) (first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4)).val] (first (rest (inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v4))).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v5)) (@total_value_prim_1 (@F.prim_bool_1 v5) (@total_prim_bool_1 v5 (transfer g1 (alternatives ((F.attributes_accessor_set_1 v4) = (F.undef_0)) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2).2).2).2).2, z14⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_can_put_5_2 v3 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] := projected (k:="spec_object_can_put_5") (xs:=[v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val]) r778 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)) (first (rest (inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.attributes_data_of_1 v4).val] := @expose_full_descriptor_some_1 (@F.attributes_data_of_1 v4) (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3)))))) z4.2.1
    have z6 : FreeList [v4.val] := @expose_attributes_data_of_1 v4 (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3)))))))) z5.1
    have z7 : Free v5.val := bounded_bool v5 (first (rest (rest (inputs "object_extensible" [v1.val,v3.val,v5.val] (positive g1)))))
    have z8 : Free (@F.spec_object_can_put_6_2 v4 v5).val := assembled (k:="spec_object_can_put_6") (xs:=[v4.val,v5.val]) r779 ⟨z6.1, z7, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_can_put_6_2 v4 v5) v6) := ⟨⟨(first (inputs "object_extensible" [v1.val,v3.val,v5.val] (positive g1))), i2, (@total_spec_object_can_put_6_2 v4 v5 (first (inputs "attributes_data_of" [v4.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v4).val] (first (rest (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4)).val] (first (rest (inputs "spec_object_can_put_5" [v3.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v4))).val] i3)))))))))) (first (rest (rest (inputs "object_extensible" [v1.val,v3.val,v5.val] (positive g1)))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z11 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z5 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, z8⟩, noMore⟩)
  (fun v0 _v1 v2 v3 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_object_can_put_6_2 v2 (@F.true_0)).val.ok = true := entry.2.2
    have z6 : Free (@F.prim_bool_1 v3).val := bounded_prim (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v2 (Stored.dataFits v2 (first (inputs "spec_object_can_put_6" [v2.val,(@F.true_0).val] i3))); exact (@total_attributes_data_writable_1 v2 (first (inputs "spec_object_can_put_6" [v2.val,(@F.true_0).val] i3)) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2))).2
    have z7 : Free (@F.value_prim_1 (@F.prim_bool_1 v3)).val := @make_value_prim_1 (@F.prim_bool_1 v3) z6
    have z8 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) z7
    have z9 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) z8
    have z10 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) before.1 z9
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)) (@total_value_prim_1 (@F.prim_bool_1 v3) (@total_prim_bool_1 v3 (transfer g1 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v2 (Stored.dataFits v2 (first (inputs "spec_object_can_put_6" [v2.val,(@F.true_0).val] i3))); exact (@total_attributes_data_writable_1 v2 (first (inputs "spec_object_can_put_6" [v2.val,(@F.true_0).val] i3)) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4).2))).2).2).2).2).2, z10⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_1_6 (@F.builtin_put_default_0) v2 v3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val] := projected (k:="spec_object_put_1") (xs:=[(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val]) r845 i3 before.2.2
    have z4 : Free (@F.spec_object_can_put_2 v3 v4).val := assembled (k:="spec_object_can_put") (xs:=[v3.val,v4.val]) r774 ⟨z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_can_put_2 v3 v4) v7) := ⟨⟨i1, i2, (@total_spec_object_can_put_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (rest (inputs "spec_object_put_1" [(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z7 : Free v7.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_object_put_2_6 v2 v3 v4 v5 v6 v7).val := assembled (k:="spec_object_put_2") (xs:=[v2.val,v3.val,v4.val,v5.val,v6.val,v7.val]) r846 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z3.2.2.2.2.2.1, z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_put_2_6 v2 v3 v4 v5 v6 v7) v8) := ⟨⟨i1, i2, (@total_spec_object_put_2_6 v2 v3 v4 v5 v6 v7 (first (rest (inputs "spec_object_put_1" [(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val] i3))) (Witness.total v3 rfl) (first (rest (rest (rest (inputs "spec_object_put_1" [(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_put_1" [(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val] i3)))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_put_1" [(@F.builtin_put_default_0).val,v2.val,v3.val,v4.val,v5.val,v6.val] i3))))))) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z11 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_2_6 v3 v4 v5 v6 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] := projected (k:="spec_object_put_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val]) r846 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))) z3.2.2.2.2.2.1
    have z8 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z9 : Free (@F.spec_error_or_void_2 v7 (@F.native_error_type_0)).val := assembled (k:="spec_error_or_void") (xs:=[v7.val,(@F.native_error_type_0).val]) r721 ⟨z3.2.2.2.2.1, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3))))))))), i2, (@total_spec_error_or_void_2 v7 (@F.native_error_type_0) (first (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val] i3)))))) (@total_native_error_type_0).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v8.val.ok = true := (firstChild prior h1).1
    have z12 : Free v8.val := (firstChild prior h1).2
    exact ⟨⟨d1, z12⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_2_6 v3 v4 v5 v6 v7 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] := projected (k:="spec_object_put_2") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val]) r846 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (rest (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))) z3.2.2.2.2.2.1
    have z8 : Free (@F.spec_object_get_own_prop_2 v4 v5).val := assembled (k:="spec_object_get_own_prop") (xs:=[v4.val,v5.val]) r832 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_object_get_own_prop_2 v4 v5) v9) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))), i2, (@total_spec_object_get_own_prop_2 v4 v5 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z11 : Free v9.val := (firstChild prior h1).2
    have z12 : Free (@F.spec_object_put_3_6 v3 v4 v5 v6 v7 v9).val := assembled (k:="spec_object_put_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v9.val]) r847 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z11, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_put_3_6 v3 v4 v5 v6 v7 v9) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))))))), i2, (@total_spec_object_put_3_6 v3 v4 v5 v6 v7 v9 (first (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)) (Witness.total v4 rfl) (first (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))) (first (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_put_2" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val] i3)))))) d1).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z15 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z15⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_3_6 (@F.value_object_1 v3) v4 v5 v6 v7 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] := projected (k:="spec_object_put_3") (xs:=[(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val]) r847 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)) (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))) z3.2.2.2.2.2.1
    have z7 : Free (@F.Some_1 .t_value v6).val := assembled (k:="Some") (xs:=[v6.val]) r70 ⟨z3.2.2.2.1, trivial⟩
    have z8 : Free (@F.descriptor_intro_6 (@F.Some_1 .t_value v6) (@F.None_0 .t_bool) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool)).val := @make_descriptor_intro_6 (@F.Some_1 .t_value v6) (@F.None_0 .t_bool) (@F.None_0 .t_value) (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_bool) z7
    have z9 : Free v9.val := moved g1 z8
    have z10 : Free (@F.spec_object_define_own_prop_4 v4 v5 v9 v7).val := assembled (k:="spec_object_define_own_prop") (xs:=[v4.val,v5.val,v9.val,v7.val]) r788 ⟨z3.2.1, z3.2.2.1, z9, z3.2.2.2.2.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_4 v4 v5 v9 v7) v10) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))), i2, (@total_spec_object_define_own_prop_4 v4 v5 v9 v7 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))) (transfer g1 (onlyValue v6 (first (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))).2) (first (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v10.val.ok = true := (firstChild prior h2).1
    have z13 : Free v10.val := (firstChild prior h2).2
    have z14 : Free (@F.spec_object_put_5_1 v10).val := assembled (k:="spec_object_put_5") (xs:=[v10.val]) r849 ⟨z13, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_object_put_5_1 v10) v11) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_object_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))), i2, (@total_spec_object_put_5_1 v10 d2).2⟩, ⟨z4.1, before.2.1, z14⟩⟩
    have d3 : v11.val.ok = true := (later prior h3).1
    have z17 : Free v11.val := (later prior h3).2
    exact ⟨⟨d3, z17⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_3_6 (@F.value_prim_1 v3) v4 v5 v6 v7 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_prim_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] := projected (k:="spec_object_put_3") (xs:=[(@F.value_prim_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val]) r847 i3 before.2.2
    have z5 : FreeList [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)) (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_prim_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))) z3.2.2.2.2.2.1
    have z8 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z9 : Free (@F.spec_error_or_void_2 v7 (@F.native_error_type_0)).val := assembled (k:="spec_error_or_void") (xs:=[v7.val,(@F.native_error_type_0).val]) r721 ⟨z3.2.2.2.2.1, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_error_or_void_2 v7 (F.native_error_type_0)) v9) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8)).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_prim_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3))))))))), i2, (@total_spec_error_or_void_2 v7 (@F.native_error_type_0) (first (rest (rest (rest (rest (inputs "spec_object_put_3" [(@F.value_prim_1 v3).val,v4.val,v5.val,v6.val,v7.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v8))).val] i3)))))) (@total_native_error_type_0).2).2⟩, ⟨z5.1, before.2.1, z9⟩⟩
    have d1 : v9.val.ok = true := (firstChild prior h1).1
    have z12 : Free v9.val := (firstChild prior h1).2
    exact ⟨⟨d1, z12⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _v8 v9 v10 v11 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_3_6 v3 v4 v5 v6 v7 (@F.ret_2 .t_full_descriptor v1 v11)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] := projected (k:="spec_object_put_3") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val]) r847 i3 before.2.2
    have z4 : FreeList [v1.val,v11.val] := @expose_ret_2 .t_full_descriptor v1 v11 (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3))))))) z3.2.2.2.2.2.1
    have z5 : Free (@F.spec_object_get_prop_2 v4 v5).val := assembled (k:="spec_object_get_prop") (xs:=[v4.val,v5.val]) r835 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_object_get_prop_2 v4 v5) v9) := ⟨⟨(first (inputs "ret" [v1.val,v11.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3))))))))), i2, (@total_spec_object_get_prop_2 v4 v5 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d2 : v9.val.ok = true := (firstChild prior h2).1
    have z8 : Free v9.val := (firstChild prior h2).2
    have z9 : Free (@F.spec_object_put_4_6 v3 v4 v5 v6 v7 v9).val := assembled (k:="spec_object_put_4") (xs:=[v3.val,v4.val,v5.val,v6.val,v7.val,v9.val]) r848 ⟨z3.1, z3.2.1, z3.2.2.1, z3.2.2.2.1, z3.2.2.2.2.1, z8, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_object_put_4_6 v3 v4 v5 v6 v7 v9) v10) := ⟨⟨(first (inputs "ret" [v1.val,v11.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3))))))))), i2, (@total_spec_object_put_4_6 v3 v4 v5 v6 v7 v9 (first (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3)) (Witness.total v4 rfl) (first (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3)))) (first (rest (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3))))) (first (rest (rest (rest (rest (inputs "spec_object_put_3" [v3.val,v4.val,v5.val,v6.val,v7.val,(@F.ret_2 .t_full_descriptor v1 v11).val] i3)))))) d2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d3 : v10.val.ok = true := (later prior h3).1
    have z12 : Free v10.val := (later prior h3).2
    exact ⟨⟨d3, z12⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 _v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _g1 _g2 _g3 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_4_6 v5 v6 v7 v8 v9 (@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10)))).val.ok = true := entry.2.2
    have z3 : FreeList [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] := projected (k:="spec_object_put_4") (xs:=[v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val]) r848 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10)).val] := @expose_dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10)) (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] i3))))))) z3.2.2.2.2.2.1
    have z9 : Free v4.val := bounded_object_loc v4 (Witness.total v4 rfl)
    have z10 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z11 : Free (@F.sym47 .t_value v8 (@F.nil_0 .t_value)).val := @make_sym47 .t_value v8 (@F.nil_0 .t_value) z3.2.2.2.1 z10
    have z12 : Free (@F.spec_call_3 v4 v5 (@F.sym47 .t_value v8 (@F.nil_0 .t_value))).val := assembled (k:="spec_call") (xs:=[v4.val,v5.val,(@F.sym47 .t_value v8 (@F.nil_0 .t_value)).val]) r543 ⟨z9, z3.1, z11, trivial⟩
    have h4 : Ready (.expr v1 v2 (F.spec_call_3 v4 v5 (F.sym47 v8 (F.nil_0))) v11) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10)).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] i3))))))))), i2, (@total_spec_call_3 v4 v5 (@F.sym47 .t_value v8 (@F.nil_0 .t_value)) (Witness.total v4 rfl) (first (inputs "spec_object_put_4" [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] i3)) (@total_sym47 .t_value v8 (@F.nil_0 .t_value) (first (rest (rest (rest (inputs "spec_object_put_4" [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] i3))))) (@total_nil_0 .t_value).2).2).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d4 : v11.val.ok = true := (firstChild prior h4).1
    have z15 : Free v11.val := (firstChild prior h4).2
    have z16 : Free (@F.spec_object_put_5_1 v11).val := assembled (k:="spec_object_put_5") (xs:=[v11.val]) r849 ⟨z15, trivial⟩
    have h5 : Ready (.expr v1 v2 (F.spec_object_put_5_1 v11) v12) := ⟨⟨(first (inputs "dret" [v1.val,(@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10)).val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [v5.val,v6.val,v7.val,v8.val,v9.val,(@F.dret_2 v1 (@F.full_descriptor_some_1 (@F.attributes_accessor_of_1 v10))).val] i3))))))))), i2, (@total_spec_object_put_5_1 v11 d4).2⟩, ⟨z4.1, before.2.1, z16⟩⟩
    have d5 : v12.val.ok = true := (later prior h5).1
    have z19 : Free v12.val := (later prior h5).2
    exact ⟨⟨d5, z19⟩, twoMore h4 h5⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _v9 v10 v11 v12 _g1 g2 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_4_6 (@F.value_object_1 v4) v5 v6 v7 v8 (@F.dret_2 v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] := projected (k:="spec_object_put_4") (xs:=[(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val]) r848 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_dret_2 v1 v3 (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3))))))) z3.2.2.2.2.2.1
    have z5 : Free (@F.descriptor_intro_data_4 v7 (@F.true_0) (@F.true_0) (@F.true_0)).val := @make_descriptor_intro_data_4 v7 (@F.true_0) (@F.true_0) (@F.true_0) (by obtain ⟨w_0_0, w_0_1⟩ := shapeValue v7 (Stored.valueFits v7 (first (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3)))))); exact (@total_descriptor_intro_data_4 v7 (@F.true_0) (@F.true_0) (@F.true_0) (first (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3))))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2 w_0_0 w_0_1).2) z3.2.2.2.1
    have z6 : Free v10.val := moved g2 z5
    have z7 : Free (@F.spec_object_define_own_prop_4 v5 v6 v10 v8).val := assembled (k:="spec_object_define_own_prop") (xs:=[v5.val,v6.val,v10.val,v8.val]) r788 ⟨z3.2.1, z3.2.2.1, z6, z3.2.2.2.2.1, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_4 v5 v6 v10 v8) v11) := ⟨⟨(first (inputs "dret" [v1.val,v3.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3))))))))), i2, (@total_spec_object_define_own_prop_4 v5 v6 v10 v8 (Witness.total v5 rfl) (first (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3)))) (transfer g2 (by obtain ⟨w_0_0, w_0_1⟩ := shapeValue v7 (Stored.valueFits v7 (first (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3)))))); exact (@total_descriptor_intro_data_4 v7 (@F.true_0) (@F.true_0) (@F.true_0) (first (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3))))) (@total_true_0).2 (@total_true_0).2 (@total_true_0).2 w_0_0 w_0_1).2)) (first (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d3 : v11.val.ok = true := (firstChild prior h3).1
    have z10 : Free v11.val := (firstChild prior h3).2
    have z11 : Free (@F.spec_object_put_5_1 v11).val := assembled (k:="spec_object_put_5") (xs:=[v11.val]) r849 ⟨z10, trivial⟩
    have h4 : Ready (.expr v1 v2 (F.spec_object_put_5_1 v11) v12) := ⟨⟨(first (inputs "dret" [v1.val,v3.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_object_1 v4).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v3).val] i3))))))))), i2, (@total_spec_object_put_5_1 v11 d3).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d4 : v12.val.ok = true := (later prior h4).1
    have z14 : Free v12.val := (later prior h4).2
    exact ⟨⟨d4, z14⟩, twoMore h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 _v9 v10 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_put_4_6 (@F.value_prim_1 v3) v5 v6 v7 v8 (@F.dret_2 v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.value_prim_1 v3).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v4).val] := projected (k:="spec_object_put_4") (xs:=[(@F.value_prim_1 v3).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v4).val]) r848 i3 before.2.2
    have z5 : FreeList [v1.val,v4.val] := @expose_dret_2 v1 v4 (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_prim_1 v3).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v4).val] i3))))))) z3.2.2.2.2.2.1
    have z6 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z7 : Free (@F.spec_error_or_void_2 v8 (@F.native_error_type_0)).val := assembled (k:="spec_error_or_void") (xs:=[v8.val,(@F.native_error_type_0).val]) r721 ⟨z3.2.2.2.2.1, z6, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_error_or_void_2 v8 (F.native_error_type_0)) v10) := ⟨⟨(first (inputs "dret" [v1.val,v4.val] (first (rest (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_prim_1 v3).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v4).val] i3))))))))), i2, (@total_spec_error_or_void_2 v8 (@F.native_error_type_0) (first (rest (rest (rest (rest (inputs "spec_object_put_4" [(@F.value_prim_1 v3).val,v5.val,v6.val,v7.val,v8.val,(@F.dret_2 v1 v4).val] i3)))))) (@total_native_error_type_0).2).2⟩, ⟨z5.1, before.2.1, z7⟩⟩
    have d2 : v10.val.ok = true := (firstChild prior h2).1
    have z10 : Free v10.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.spec_object_put_5_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] := projected (k:="spec_object_put_5") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r849 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v3).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v3) (first (inputs "spec_object_put_5" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)) z3.1
    have z6 : Free (@F.out_void_1 v1).val := @make_out_void_1 v1 z4.1
    exact ⟨⟨(@total_out_void_1 v1 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "spec_object_put_5" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_has_prop_1_3 (@F.builtin_has_prop_default_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_has_prop_default_0).val,v2.val,v3.val] := projected (k:="spec_object_has_prop_1") (xs:=[(@F.builtin_has_prop_default_0).val,v2.val,v3.val]) r842 i3 before.2.2
    have z4 : Free (@F.spec_object_get_prop_2 v2 v3).val := assembled (k:="spec_object_get_prop") (xs:=[v2.val,v3.val]) r835 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_prop_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_object_get_prop_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_has_prop_1" [(@F.builtin_has_prop_default_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_object_has_prop_2_1 v4).val := assembled (k:="spec_object_has_prop_2") (xs:=[v4.val]) r843 ⟨z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_has_prop_2_1 v4) v5) := ⟨⟨i1, i2, (@total_spec_object_has_prop_2_1 v4 d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 g1 entry before _prior => by
    have i3 : (@F.spec_object_has_prop_2_1 (@F.ret_2 .t_full_descriptor v1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.ret_2 .t_full_descriptor v1 v3).val] := projected (k:="spec_object_has_prop_2") (xs:=[(@F.ret_2 .t_full_descriptor v1 v3).val]) r843 i3 before.2.2
    have z4 : FreeList [v1.val,v3.val] := @expose_ret_2 .t_full_descriptor v1 v3 (first (inputs "spec_object_has_prop_2" [(@F.ret_2 .t_full_descriptor v1 v3).val] i3)) z3.1
    have z9 : Free (@F.prim_bool_1 v4).val := bounded_prim (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (alternatives (v3 = (F.full_descriptor_undef_0)) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2
    have z10 : Free (@F.value_prim_1 (@F.prim_bool_1 v4)).val := @make_value_prim_1 (@F.prim_bool_1 v4) z9
    have z11 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) z10
    have z12 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) z11
    have z13 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) z4.1 z12
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (inputs "ret" [v1.val,v3.val] (first (inputs "spec_object_has_prop_2" [(@F.ret_2 .t_full_descriptor v1 v3).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (alternatives (v3 = (F.full_descriptor_undef_0)) (@F.false_0) (@F.true_0) (@total_false_0).2 (@total_true_0).2))).2).2).2).2).2, z13⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_delete_1_4 (@F.builtin_delete_default_0) v2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_delete_default_0).val,v2.val,v3.val,v4.val] := projected (k:="spec_object_delete_1") (xs:=[(@F.builtin_delete_default_0).val,v2.val,v3.val,v4.val]) r826 i3 before.2.2
    have z4 : Free (@F.spec_object_get_own_prop_2 v2 v3).val := assembled (k:="spec_object_get_own_prop") (xs:=[v2.val,v3.val]) r832 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_2 v2 v3) v6) := ⟨⟨i1, i2, (@total_spec_object_get_own_prop_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_delete_1" [(@F.builtin_delete_default_0).val,v2.val,v3.val,v4.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z7 : Free v6.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_object_delete_2_4 v2 v3 v4 v6).val := assembled (k:="spec_object_delete_2") (xs:=[v2.val,v3.val,v4.val,v6.val]) r827 ⟨z3.2.1, z3.2.2.1, z3.2.2.2.1, z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_delete_2_4 v2 v3 v4 v6) v5) := ⟨⟨i1, i2, (@total_spec_object_delete_2_4 v2 v3 v4 v6 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_delete_1" [(@F.builtin_delete_default_0).val,v2.val,v3.val,v4.val] i3)))) (first (rest (rest (rest (inputs "spec_object_delete_1" [(@F.builtin_delete_default_0).val,v2.val,v3.val,v4.val] i3))))) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z11 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 entry before _prior => by
    have i3 : (@F.spec_object_delete_2_4 v3 v4 v5 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] := projected (k:="spec_object_delete_2") (xs:=[v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r827 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_undef_0).val] := @expose_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) (first (rest (rest (rest (inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))))) z3.2.2.2.1
    have z5 : Free (@F.prim_bool_1 (@F.true_0)).val := bounded_prim (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.true_0)) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) z7
    have z9 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) z4.1 z8
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (rest (inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, z9⟩, noMore⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 v7 _g1 g2 entry before _prior => by
    have i3 : (@F.spec_object_delete_2_4 v3 v4 v5 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] := projected (k:="spec_object_delete_2") (xs:=[v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val]) r827 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 v6).val] := @expose_ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6) (first (rest (rest (rest (inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] i3))))) z3.2.2.2.1
    have z8 : Free v7.val := erased v1 v3 v4 v7 g2 z4.1
    have z9 : Free (@F.prim_bool_1 (@F.true_0)).val := bounded_prim (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2
    have z10 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.true_0)) z9
    have z11 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) z10
    have z12 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) z11
    have z13 : Free (@F.out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val := @make_out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) z8 z12
    exact ⟨⟨(@total_out_ter_2 v7 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (rest (rest (rest (inputs "object_rem_property" [v1.val,v3.val,v4.val,v7.val] (positive g2)))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, z13⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_delete_2_4 v3 v4 v5 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] := projected (k:="spec_object_delete_2") (xs:=[v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val]) r827 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_some_1 v6).val] := @expose_ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6) (first (rest (rest (rest (inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] i3))))) z3.2.2.2.1
    have z8 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z9 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z10 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z9
    have z11 : Free (@F.spec_error_or_cst_3 v5 (@F.native_error_type_0) (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := assembled (k:="spec_error_or_cst") (xs:=[v5.val,(@F.native_error_type_0).val,(@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val]) r720 ⟨z3.2.2.1, z8, z10, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_error_or_cst_3 v5 (F.native_error_type_0) (F.false_0)) v7) := ⟨⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (rest (inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] i3))))))), i2, (@total_spec_error_or_cst_3 v5 (@F.native_error_type_0) (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (first (rest (rest (inputs "spec_object_delete_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v6)).val] i3)))) (@total_native_error_type_0).2 (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v7.val.ok = true := (firstChild prior h2).1
    have z14 : Free v7.val := (firstChild prior h2).2
    exact ⟨⟨d2, z14⟩, oneMore h2⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
