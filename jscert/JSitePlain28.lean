import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily28 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family28 cfg g xs) : Transfer g xs :=
  Execution.Family28.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_is_prototype_of_2_2_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))) v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] := projected (k:="spec_call_object_proto_is_prototype_of_2_2") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val]) r642 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (inputs "spec_call_object_proto_is_prototype_of_2_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] i3)) z3.1
    have z7 : Free v4.val := bounded_object_loc v4 (Witness.total v4 rfl)
    have z8 : Free (@F.spec_call_object_proto_is_prototype_of_2_3_2 v4 v3).val := assembled (k:="spec_call_object_proto_is_prototype_of_2_3") (xs:=[v4.val,v3.val]) r643 ⟨z7, z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_object_proto_is_prototype_of_2_3_2 v4 v3) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] (first (inputs "spec_call_object_proto_is_prototype_of_2_2" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val,v3.val] i3)))), i2, (@total_spec_call_object_proto_is_prototype_of_2_3_2 v4 v3 (Witness.total v4 rfl) (Witness.total v3 rfl)).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z11 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [v3.val,v2.val] := projected (k:="spec_call_object_proto_is_prototype_of_2_3") (xs:=[v3.val,v2.val]) r643 (@total_spec_call_object_proto_is_prototype_of_2_3_2 v3 v2 (Witness.total v3 rfl) (Witness.total v2 rfl)).2 before.2.2
    have z4 : Free v4.val := objectProto v0 v2 v4 g1 before.1
    have z5 : Free (@F.spec_call_object_proto_is_prototype_of_2_4_2 v3 v4).val := assembled (k:="spec_call_object_proto_is_prototype_of_2_4") (xs:=[v3.val,v4.val]) r644 ⟨z3.1, z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_4_2 v3 v4) v5) := ⟨⟨(first (inputs "object_proto" [v0.val,v2.val,v4.val] (positive g1))), i2, (@total_spec_call_object_proto_is_prototype_of_2_4_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "object_proto" [v0.val,v2.val,v4.val] (positive g1)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z8 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z5 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, z9⟩, noMore⟩)
  (fun v0 _v1 _v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.prim_bool_1 (@F.true_0)).val := bounded_prim (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2
    have z5 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.true_0)) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [v2.val,(@F.value_object_1 v3).val] := projected (k:="spec_call_object_proto_is_prototype_of_2_4") (xs:=[v2.val,(@F.value_object_1 v3).val]) r644 (@total_spec_call_object_proto_is_prototype_of_2_4_2 v2 (@F.value_object_1 v3) (Witness.total v2 rfl) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2 before.2.2
    have z4 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z5 : Free (@F.spec_call_object_proto_is_prototype_of_2_3_2 v2 v3).val := assembled (k:="spec_call_object_proto_is_prototype_of_2_3") (xs:=[v2.val,v3.val]) r643 ⟨z3.1, z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_proto_is_prototype_of_2_3_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_call_object_proto_is_prototype_of_2_3_2 v2 v3 (Witness.total v2 rfl) (Witness.total v3 rfl)).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_object_proto_prop_is_enumerable_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_object_proto_prop_is_enumerable_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_object_proto_prop_is_enumerable_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z4 : Free (@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val := fromArgs v5 (@F.sym47 .t_value v2 (@F.nil_0 .t_value)) g1 z3.2.2.1
    have z5 : FreeList [v2.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v2 (@F.nil_0 .t_value) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))) z4
    have z6 : Free (@F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v4).val := assembled (k:="spec_call_object_proto_prop_is_enumerable_1") (xs:=[v2.val,v4.val]) r645 ⟨z5.1, z3.2.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v4) v3) := ⟨⟨i1, i2, (@total_spec_call_object_proto_prop_is_enumerable_1_2 v2 v4 (first (inputs "::" [v2.val,(@F.nil_0 .t_value).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v2 (@F.nil_0 .t_value)).val] (positive g1)))))) (first (rest (inputs "spec_call_prealloc" [(@F.prealloc_object_proto_prop_is_enumerable_0).val,v4.val,v5.val] i3)))).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z9 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_1_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_call_object_proto_prop_is_enumerable_1") (xs:=[v2.val,v3.val]) r645 i3 before.2.2
    have z4 : Free (@F.spec_to_string_1 v2).val := assembled (k:="spec_to_string") (xs:=[v2.val]) r898 ⟨z3.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_to_string_1 v2) v5) := ⟨⟨i1, i2, (@total_spec_to_string_1 v2 (first (inputs "spec_call_object_proto_prop_is_enumerable_1" [v2.val,v3.val] i3))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z7 : Free v5.val := (firstChild prior h1).2
    have z8 : Free (@F.spec_call_object_proto_prop_is_enumerable_2_2 v3 v5).val := assembled (k:="spec_call_object_proto_prop_is_enumerable_2") (xs:=[v3.val,v5.val]) r646 ⟨z3.2.1, z7, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_object_proto_prop_is_enumerable_2_2 v3 v5) v4) := ⟨⟨i1, i2, (@total_spec_call_object_proto_prop_is_enumerable_2_2 v3 v5 (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_1" [v2.val,v3.val] i3))) d1).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z11 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z11⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_2_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] := projected (k:="spec_call_object_proto_prop_is_enumerable_2") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r646 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))) z3.2.1
    have z5 : FreeList [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] := @expose_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))) z4.2.1
    have z6 : FreeList [(@F.value_prim_1 (@F.prim_string_1 v4)).val] := @expose_resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))) z5.1
    have z7 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))) z6.1
    have z8 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))))))))))) z7.1
    have z9 : Free (@F.spec_to_object_1 v3).val := assembled (k:="spec_to_object") (xs:=[v3.val]) r894 ⟨z3.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_to_object_1 v3) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_to_object_1 v3 (first (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z12 : Free v6.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_call_object_proto_prop_is_enumerable_3_2 v6 v4).val := assembled (k:="spec_call_object_proto_prop_is_enumerable_3") (xs:=[v6.val,v4.val]) r647 ⟨z12, z8.1, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_3_2 v6 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))), i2, (@total_spec_call_object_proto_prop_is_enumerable_3_2 v6 v4 d1 (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (inputs "resvalue_value" [(@F.value_prim_1 (@F.prim_string_1 v4)).val] (first (inputs "res_normal" [(@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))).val] (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_2" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))))))))))))).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z16 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_3_2 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))) v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] := projected (k:="spec_call_object_proto_prop_is_enumerable_3") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val]) r647 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "spec_call_object_proto_prop_is_enumerable_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)) z3.1
    have z7 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z8 : Free (@F.spec_object_get_own_prop_2 v3 v4).val := assembled (k:="spec_object_get_own_prop") (xs:=[v3.val,v4.val]) r832 ⟨z7, z3.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_object_get_own_prop_2 v3 v4) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_object_get_own_prop_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "spec_call_object_proto_prop_is_enumerable_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z11 : Free v6.val := (firstChild prior h1).2
    have z12 : Free (@F.spec_call_object_proto_prop_is_enumerable_4_1 v6).val := assembled (k:="spec_call_object_proto_prop_is_enumerable_4") (xs:=[v6.val]) r648 ⟨z11, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_call_object_proto_prop_is_enumerable_4_1 v6) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_3" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val,v4.val] i3)))), i2, (@total_spec_call_object_proto_prop_is_enumerable_4_1 v6 d1).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z15 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z15⟩, twoMore h1 h2⟩)
  (fun v0 _v1 _v2 entry before _prior => by
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.dret_2 v0 (@F.full_descriptor_undef_0)).val] := projected (k:="spec_call_object_proto_prop_is_enumerable_4") (xs:=[(@F.dret_2 v0 (@F.full_descriptor_undef_0)).val]) r648 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.full_descriptor_undef_0).val] := @expose_dret_2 v0 (@F.full_descriptor_undef_0) (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_undef_0)).val] i3)) z3.1
    have z5 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) z4.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "dret" [v0.val,(@F.full_descriptor_undef_0).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_undef_0)).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, z9⟩, noMore⟩)
  (fun v0 _v1 _v2 v3 v4 g1 entry before _prior => by
    have i3 : (@F.spec_call_object_proto_prop_is_enumerable_4_1 (@F.dret_2 v0 (@F.full_descriptor_some_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] := projected (k:="spec_call_object_proto_prop_is_enumerable_4") (xs:=[(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val]) r648 i3 before.2.2
    have z4 : FreeList [v0.val,(@F.full_descriptor_some_1 v3).val] := @expose_dret_2 v0 (@F.full_descriptor_some_1 v3) (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] i3)) z3.1
    have z8 : Free (@F.prim_bool_1 v4).val := bounded_prim (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapeAttr v3 (Stored.attrFits v3 (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] i3)))))))); exact (@total_attributes_enumerable_1 v3 (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] i3))))))) w_0_0 w_0_1).2))).2
    have z9 : Free (@F.value_prim_1 (@F.prim_bool_1 v4)).val := @make_value_prim_1 (@F.prim_bool_1 v4) z8
    have z10 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) z9
    have z11 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) z10
    have z12 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) z4.1 z11
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (inputs "dret" [v0.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] i3)))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)) (@total_value_prim_1 (@F.prim_bool_1 v4) (@total_prim_bool_1 v4 (transfer g1 (by obtain ⟨w_0_0, w_0_1⟩ := shapeAttr v3 (Stored.attrFits v3 (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] i3)))))))); exact (@total_attributes_enumerable_1 v3 (first (inputs "full_descriptor_some" [v3.val] (first (rest (inputs "dret" [v0.val,(@F.full_descriptor_some_1 v3).val] (first (inputs "spec_call_object_proto_prop_is_enumerable_4" [(@F.dret_2 v0 (@F.full_descriptor_some_1 v3)).val] i3))))))) w_0_0 w_0_1).2))).2).2).2).2).2, z12⟩, noMore⟩)
  (fun v0 _v1 _v2 _v3 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.undef_0).val := bounded_prim (@F.undef_0) (@total_undef_0).2
    have z5 : Free (@F.value_prim_1 (@F.undef_0)).val := @make_value_prim_1 (@F.undef_0) z4
    have z6 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) z5
    have z7 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) z6
    have z8 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) before.1 z7
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.undef_0)) (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2).2).2).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_1_4 (@F.builtin_get_function_0) v2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_get_function_0).val,v2.val,v3.val,v4.val] := projected (k:="spec_object_get_1") (xs:=[(@F.builtin_get_function_0).val,v2.val,v3.val,v4.val]) r829 i3 before.2.2
    have z4 : Free (@F.builtin_get_default_0).val := assembled (k:="builtin_get_default") (xs:=[]) r129 trivial
    have z5 : Free (@F.spec_object_get_1_4 (@F.builtin_get_default_0) v2 v3 v4).val := assembled (k:="spec_object_get_1") (xs:=[(@F.builtin_get_default_0).val,v2.val,v3.val,v4.val]) r829 ⟨z4, z3.2.1, z3.2.2.1, z3.2.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_get_1_4 (F.builtin_get_default_0) v2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_object_get_1_4 (@F.builtin_get_default_0) v2 v3 v4 (@total_builtin_get_default_0).2 (first (rest (inputs "spec_object_get_1" [(@F.builtin_get_function_0).val,v2.val,v3.val,v4.val] i3))) (Witness.total v3 rfl) (first (rest (rest (rest (inputs "spec_object_get_1" [(@F.builtin_get_function_0).val,v2.val,v3.val,v4.val] i3)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_function_get_1_3 v3 v4 v5).val := assembled (k:="spec_function_get_1") (xs:=[v3.val,v4.val,v5.val]) r736 ⟨z3.2.2.1, z3.2.2.2.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_function_get_1_3 v3 v4 v5) v6) := ⟨⟨i1, i2, (@total_spec_function_get_1_3 v3 v4 v5 (Witness.total v3 rfl) (first (rest (rest (rest (inputs "spec_object_get_1" [(@F.builtin_get_function_0).val,v2.val,v3.val,v4.val] i3))))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_get_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] := projected (k:="spec_function_get_1") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r736 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v5)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)) (first (rest (rest (inputs "spec_function_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))) z3.2.2.1
    have z7 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z8 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z7, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v6) := ⟨⟨(first (inputs "spec_function_get_error_case" [v1.val,v4.val,v5.val] (positive g1))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z11 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry before _prior => by
    have i3 : (@F.spec_function_get_1_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] := projected (k:="spec_function_get_1") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val]) r736 i3 before.2.2
    exact ⟨⟨(first (rest (rest (inputs "spec_function_get_1" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v5))).val] i3)))), z3.2.2.1⟩, noMore⟩)
  (fun v0 v1 v2 _v3 _v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v2) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v2.val.ok = true := (firstChild prior h2).1
    have z8 : Free v2.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 g2 g3 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_call_0) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_function_proto_call_0).val,v4.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_function_proto_call_0).val,v4.val,v5.val]) r655 i3 before.2.2
    have z5 : Free (@F.sym42 .t_value (.seq .t_value) v6 v7).val := splitArgs v5 (@F.sym42 .t_value (.seq .t_value) v6 v7) g3 z3.2.2.1
    have z6 : FreeList [v6.val,v7.val] := projected (k:=",") (xs:=[v6.val,v7.val]) r42 (first (rest (inputs "arguments_first_and_rest" [v5.val,(@F.sym42 .t_value (.seq .t_value) v6 v7).val] (positive g3)))) z5
    have z7 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z8 : Free (@F.spec_call_3 v3 v6 v7).val := assembled (k:="spec_call") (xs:=[v3.val,v6.val,v7.val]) r543 ⟨z7, z6.1, z6.2.1, trivial⟩
    have h4 : Ready (.expr v0 v1 (F.spec_call_3 v3 v6 v7) v2) := ⟨⟨(first (inputs "is_callable" [v0.val,(@F.value_object_1 v3).val] (positive g2))), i2, (@total_spec_call_3 v3 v6 v7 (Witness.total v3 rfl) (first (inputs "," [v6.val,v7.val] (first (rest (inputs "arguments_first_and_rest" [v5.val,(@F.sym42 .t_value (.seq .t_value) v6 v7).val] (positive g3)))))) (first (rest (inputs "," [v6.val,v7.val] (first (rest (inputs "arguments_first_and_rest" [v5.val,(@F.sym42 .t_value (.seq .t_value) v6 v7).val] (positive g3)))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d4 : v2.val.ok = true := (firstChild prior h4).1
    have z11 : Free v2.val := (firstChild prior h4).2
    exact ⟨⟨d4, z11⟩, oneMore h4⟩)
  (fun v0 _v1 _v2 _v3 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z5 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, z9⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have z3 : FreeList [(@F.builtin_has_instance_function_0).val,v3.val,(@F.value_object_1 v4).val] := projected (k:="spec_object_has_instance_1") (xs:=[(@F.builtin_has_instance_function_0).val,v3.val,(@F.value_object_1 v4).val]) r840 (@total_spec_object_has_instance_1_3 (@F.builtin_has_instance_function_0) v3 (@F.value_object_1 v4) (@total_builtin_has_instance_function_0).2 (Witness.total v3 rfl) (@total_value_object_1 v4 (Witness.total v4 rfl)).2).2 before.2.2
    have z4 : Free (@F.lit30).val := bounded_string (@F.lit30) (@total_lit30).2
    have z5 : Free (@F.spec_object_get_2 v3 (@F.lit30)).val := assembled (k:="spec_object_get") (xs:=[v3.val,(@F.lit30).val]) r828 ⟨z3.2.1, z4, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v3 (F.lit30)) v0) := ⟨⟨i1, i2, (@total_spec_object_get_2 v3 (@F.lit30) (Witness.total v3 rfl) (@total_lit30).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v0.val.ok = true := (firstChild prior h1).1
    have z8 : Free v0.val := (firstChild prior h1).2
    have z9 : Free v4.val := bounded_object_loc v4 (Witness.total v4 rfl)
    have z10 : Free (@F.spec_function_has_instance_1_2 v4 v0).val := assembled (k:="spec_function_has_instance_1") (xs:=[v4.val,v0.val]) r738 ⟨z9, z8, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_function_has_instance_1_2 v4 v0) v5) := ⟨⟨i1, i2, (@total_spec_function_has_instance_1_2 v4 v0 (Witness.total v4 rfl) d1).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z13 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 _g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] := projected (k:="spec_function_has_instance_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r738 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))) z3.2.1
    have z7 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z8 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z7, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_error_1 (F.native_error_type_0)) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z11 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z11⟩, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_has_instance_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] := projected (k:="spec_function_has_instance_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val]) r738 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (first (rest (inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3))) z3.2.1
    have z7 : Free v4.val := bounded_object_loc v4 (Witness.total v4 rfl)
    have z8 : Free (@F.spec_function_has_instance_2_2 v4 v3).val := assembled (k:="spec_function_has_instance_2") (xs:=[v4.val,v3.val]) r739 ⟨z7, z3.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_function_has_instance_2_2 v4 v3) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))).val] (first (rest (inputs "spec_function_has_instance_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3))))), i2, (@total_spec_function_has_instance_2_2 v4 v3 (Witness.total v4 rfl) (Witness.total v3 rfl)).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z11 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_function_has_instance_2") (xs:=[v2.val,v3.val]) r739 (@total_spec_function_has_instance_2_2 v2 v3 (Witness.total v2 rfl) (Witness.total v3 rfl)).2 before.2.2
    have z4 : Free v4.val := objectProto v0 v3 v4 g1 before.1
    have z5 : Free (@F.spec_function_has_instance_3_2 v2 v4).val := assembled (k:="spec_function_has_instance_3") (xs:=[v2.val,v4.val]) r740 ⟨z3.1, z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_function_has_instance_3_2 v2 v4) v5) := ⟨⟨(first (inputs "object_proto" [v0.val,v3.val,v4.val] (positive g1))), i2, (@total_spec_function_has_instance_3_2 v2 v4 (Witness.total v2 rfl) (first (rest (rest (inputs "object_proto" [v0.val,v3.val,v4.val] (positive g1)))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z8 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z5 : Free (@F.prim_bool_1 (@F.false_0)).val := bounded_prim (@F.prim_bool_1 (@F.false_0)) (SiteModel.Rep.clean (primBool (@F.false_0) (noRep)))
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.false_0)) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.false_0)) (primBool (@F.false_0) (noRep))))).2).2).2, z9⟩, noMore⟩)
  (fun v0 _v1 _v2 _v3 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z5 : Free (@F.prim_bool_1 (@F.true_0)).val := bounded_prim (@F.prim_bool_1 (@F.true_0)) (@total_prim_bool_1 (@F.true_0) (@total_true_0).2).2
    have z6 : Free (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))).val := @make_value_prim_1 (@F.prim_bool_1 (@F.true_0)) z5
    have z7 : Free (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))).val := @make_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) z6
    have z8 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) z7
    have z9 : Free (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val := @make_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) before.1 z8
    exact ⟨⟨(@total_out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) i1 (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))) (@total_resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))) (SiteModel.Rep.clean (primValue (@F.prim_bool_1 (@F.true_0)) (primBool (@F.true_0) (yesRep))))).2).2).2, z9⟩, noMore⟩)
  step

theorem transferFamily29 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family29 cfg g xs) : Transfer g xs :=
  Execution.Family29.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [v2.val,(@F.value_object_1 v3).val] := projected (k:="spec_function_has_instance_3") (xs:=[v2.val,(@F.value_object_1 v3).val]) r740 (@total_spec_function_has_instance_3_2 v2 (@F.value_object_1 v3) (Witness.total v2 rfl) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2 before.2.2
    have z4 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z5 : Free (@F.spec_function_has_instance_2_2 v2 v3).val := assembled (k:="spec_function_has_instance_2") (xs:=[v2.val,v3.val]) r739 ⟨z3.1, z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_function_has_instance_2_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_function_has_instance_2_2 v2 v3 (Witness.total v2 rfl) (Witness.total v3 rfl)).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _g2 g3 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_apply_0) v2 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_function_proto_apply_0).val,v2.val,v5.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_function_proto_apply_0).val,v2.val,v5.val]) r655 i3 before.2.2
    have z5 : Free (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val := fromArgs v5 (@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))) g3 z3.2.2.1
    have z6 : FreeList [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] := @expose_sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value)) rfl (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val] (positive g3)))) z5
    have z7 : FreeList [v7.val,(@F.nil_0 .t_value).val] := @expose_sym47 .t_value v7 (@F.nil_0 .t_value) rfl (first (rest (inputs "::" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val] (positive g3))))))) z6.2.1
    have z8 : Free v4.val := bounded_object_loc v4 (Witness.total v4 rfl)
    have z9 : Free (@F.spec_function_proto_apply_3 v4 v6 v7).val := assembled (k:="spec_function_proto_apply") (xs:=[v4.val,v6.val,v7.val]) r743 ⟨z8, z6.1, z7.1, trivial⟩
    have h4 : Ready (.expr v0 v1 (F.spec_function_proto_apply_3 v4 v6 v7) v3) := ⟨⟨(first (inputs "is_callable" [v0.val,v2.val] (positive g1))), i2, (@total_spec_function_proto_apply_3 v4 v6 v7 (Witness.total v4 rfl) (first (inputs "::" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val] (positive g3)))))) (first (inputs "::" [v7.val,(@F.nil_0 .t_value).val] (first (rest (inputs "::" [v6.val,(@F.sym47 .t_value v7 (@F.nil_0 .t_value)).val] (first (rest (inputs "arguments_from" [v5.val,(@F.sym47 .t_value v6 (@F.sym47 .t_value v7 (@F.nil_0 .t_value))).val] (positive g3)))))))))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d4 : v3.val.ok = true := (firstChild prior h4).1
    have z12 : Free v3.val := (firstChild prior h4).2
    exact ⟨⟨d4, z12⟩, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_3 v2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="spec_function_proto_apply") (xs:=[v2.val,v3.val,v4.val]) r743 i3 before.2.2
    have z4 : Free (@F.nil_0 .t_value).val := @make_nil_0 .t_value
    have z5 : Free (@F.spec_call_3 v2 v3 (@F.nil_0 .t_value)).val := assembled (k:="spec_call") (xs:=[v2.val,v3.val,(@F.nil_0 .t_value).val]) r543 ⟨z3.1, z3.2.1, z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_call_3 v2 v3 (F.nil_0)) v5) := ⟨⟨i1, i2, (@total_spec_call_3 v2 v3 (@F.nil_0 .t_value) (Witness.total v2 rfl) (first (rest (inputs "spec_function_proto_apply" [v2.val,v3.val,v4.val] i3))) (@total_nil_0 .t_value).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z8 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 _v4 v6 _gextra1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v6) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z8 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_3 v2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v4.val] := projected (k:="spec_function_proto_apply") (xs:=[v2.val,v3.val,v4.val]) r743 i3 before.2.2
    have z5 : Free v5.val := bounded_object_loc v5 (Witness.total v5 rfl)
    have z6 : Free (@F.lit27).val := bounded_string (@F.lit27) (@total_lit27).2
    have z7 : Free (@F.spec_object_get_2 v5 (@F.lit27)).val := assembled (k:="spec_object_get") (xs:=[v5.val,(@F.lit27).val]) r828 ⟨z5, z6, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_object_get_2 v5 (F.lit27)) v6) := ⟨⟨i1, i2, (@total_spec_object_get_2 v5 (@F.lit27) (Witness.total v5 rfl) (@total_lit27).2).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z10 : Free v6.val := (firstChild prior h2).2
    have z11 : Free (@F.spec_function_proto_apply_1_4 v2 v3 v5 v6).val := assembled (k:="spec_function_proto_apply_1") (xs:=[v2.val,v3.val,v5.val,v6.val]) r744 ⟨z3.1, z3.2.1, z5, z10, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_function_proto_apply_1_4 v2 v3 v5 v6) v7) := ⟨⟨i1, i2, (@total_spec_function_proto_apply_1_4 v2 v3 v5 v6 (Witness.total v2 rfl) (first (rest (inputs "spec_function_proto_apply" [v2.val,v3.val,v4.val] i3))) (Witness.total v5 rfl) d2).2⟩, ⟨before.1, before.2.1, z11⟩⟩
    have d3 : v7.val.ok = true := (later prior h3).1
    have z14 : Free v7.val := (later prior h3).2
    exact ⟨⟨d3, z14⟩, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_1_4 v3 v4 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] := projected (k:="spec_function_proto_apply_1") (xs:=[v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val]) r744 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6)) (first (rest (rest (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))) z3.2.2.2.1
    have z5 : FreeList [(@F.resvalue_value_1 v6).val] := @expose_res_normal_1 (@F.resvalue_value_1 v6) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))))) z4.2.1
    have z6 : FreeList [v6.val] := @expose_resvalue_value_1 v6 (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3)))))))))) z5.1
    have z7 : Free (@F.spec_to_uint32_1 v6).val := assembled (k:="spec_to_uint32") (xs:=[v6.val]) r901 ⟨z6.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_uint32_1 v6) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))), i2, (@total_spec_to_uint32_1 v6 (first (inputs "resvalue_value" [v6.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v6).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z10 : Free v7.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_function_proto_apply_2_4 v3 v4 v5 v7).val := assembled (k:="spec_function_proto_apply_2") (xs:=[v3.val,v4.val,v5.val,v7.val]) r745 ⟨z3.1, z3.2.1, z3.2.2.1, z10, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_function_proto_apply_2_4 v3 v4 v5 v7) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v6)).val] (first (rest (rest (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))))))), i2, (@total_spec_function_proto_apply_2_4 v3 v4 v5 v7 (Witness.total v3 rfl) (first (rest (inputs "spec_function_proto_apply_1" [v3.val,v4.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v6))).val] i3))) (Witness.total v5 rfl) d1).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z14 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_2_4 v3 v4 v5 (@F.ret_2 .t_int v1 v6)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] := projected (k:="spec_function_proto_apply_2") (xs:=[v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val]) r745 i3 before.2.2
    have z4 : FreeList [v1.val,v6.val] := @expose_ret_2 .t_int v1 v6 (first (rest (rest (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] i3))))) z3.2.2.2.1
    have z5 : Free (@F.sym44).val := bounded_int (@F.sym44) (@total_sym44).2
    have z6 : Free (@F.spec_function_proto_apply_get_args_3 v5 (@F.sym44) v6).val := assembled (k:="spec_function_proto_apply_get_args") (xs:=[v5.val,(@F.sym44).val,v6.val]) r747 ⟨z3.2.2.1, z5, z4.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_function_proto_apply_get_args_3 v5 (F.sym44) v6) v7) := ⟨⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] i3))))))), i2, (@total_spec_function_proto_apply_get_args_3 v5 (@F.sym44) v6 (Witness.total v5 rfl) (@total_sym44).2 (first (rest (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] i3))))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z9 : Free v7.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_function_proto_apply_3_3 v3 v4 v7).val := assembled (k:="spec_function_proto_apply_3") (xs:=[v3.val,v4.val,v7.val]) r746 ⟨z3.1, z3.2.1, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_function_proto_apply_3_3 v3 v4 v7) v8) := ⟨⟨(first (inputs "ret" [v1.val,v6.val] (first (rest (rest (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] i3))))))), i2, (@total_spec_function_proto_apply_3_3 v3 v4 v7 (Witness.total v3 rfl) (first (rest (inputs "spec_function_proto_apply_2" [v3.val,v4.val,v5.val,(@F.ret_2 .t_int v1 v6).val] i3))) d1).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v8.val.ok = true := (later prior h2).1
    have z13 : Free v8.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_apply_3_3 v3 v4 (@F.ret_2 (.seq .t_value) v1 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] := projected (k:="spec_function_proto_apply_3") (xs:=[v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val]) r746 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 (.seq .t_value) v1 v5 (first (rest (rest (inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] i3)))) z3.2.2.1
    have z5 : Free (@F.spec_call_3 v3 v4 v5).val := assembled (k:="spec_call") (xs:=[v3.val,v4.val,v5.val]) r543 ⟨z3.1, z3.2.1, z4.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_call_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] i3)))))), i2, (@total_spec_call_3 v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] i3))) (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_function_proto_apply_3" [v3.val,v4.val,(@F.ret_2 (.seq .t_value) v1 v5).val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 _v2 v3 _v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z4, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z8 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 g1 _g2 g3 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_prealloc_3 (@F.prealloc_function_proto_bind_0) v2 v7).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.prealloc_function_proto_bind_0).val,v2.val,v7.val] := projected (k:="spec_call_prealloc") (xs:=[(@F.prealloc_function_proto_bind_0).val,v2.val,v7.val]) r655 i3 before.2.2
    have z5 : Free (@F.sym42 .t_value (.seq .t_value) v4 v5).val := splitArgs v7 (@F.sym42 .t_value (.seq .t_value) v4 v5) g3 z3.2.2.1
    have z6 : FreeList [v4.val,v5.val] := projected (k:=",") (xs:=[v4.val,v5.val]) r42 (first (rest (inputs "arguments_first_and_rest" [v7.val,(@F.sym42 .t_value (.seq .t_value) v4 v5).val] (positive g3)))) z5
    have z7 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z8 : Free (@F.spec_function_proto_bind_1_3 v3 v4 v5).val := assembled (k:="spec_function_proto_bind_1") (xs:=[v3.val,v4.val,v5.val]) r751 ⟨z7, z6.1, z6.2.1, trivial⟩
    have h4 : Ready (.expr v0 v1 (F.spec_function_proto_bind_1_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "is_callable" [v0.val,v2.val] (positive g1))), i2, (@total_spec_function_proto_bind_1_3 v3 v4 v5 (Witness.total v3 rfl) (first (inputs "," [v4.val,v5.val] (first (rest (inputs "arguments_first_and_rest" [v7.val,(@F.sym42 .t_value (.seq .t_value) v4 v5).val] (positive g3)))))) (first (rest (inputs "," [v4.val,v5.val] (first (rest (inputs "arguments_first_and_rest" [v7.val,(@F.sym42 .t_value (.seq .t_value) v4 v5).val] (positive g3)))))))).2⟩, ⟨before.1, before.2.1, z8⟩⟩
    have d4 : v6.val.ok = true := (firstChild prior h4).1
    have z11 : Free v6.val := (firstChild prior h4).2
    exact ⟨⟨d4, z11⟩, oneMore h4⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 g1 g2 g3 g4 g5 g6 g7 g8 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_1_3 v4 v5 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v6.val] := projected (k:="spec_function_proto_bind_1") (xs:=[v4.val,v5.val,v6.val]) r751 i3 before.2.2
    have z4 : Free (@F.lit12).val := bounded_string (@F.lit12) (@total_lit12).2
    have z5 : Free (@F.object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12)).val := @make_object_new_2 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) z4
    have z6 : Free v7.val := moved g1 z5
    have z7 : Free (@F.builtin_get_function_0).val := assembled (k:="builtin_get_function") (xs:=[]) r130 trivial
    have z8 : Free (@F.object_with_get_2 v7 (@F.builtin_get_function_0)).val := @make_object_with_get_2 v7 (@F.builtin_get_function_0) z6 z7
    have z9 : Free v8.val := moved g2 z8
    have z10 : Free (@F.None_0 (.seq .t_env_loc)).val := assembled (k:="None") (xs:=[]) r69 trivial
    have z11 : Free (@F.None_0 (.seq .t_string)).val := assembled (k:="None") (xs:=[]) r69 trivial
    have z12 : Free (@F.None_0 .t_funcbody).val := assembled (k:="None") (xs:=[]) r69 trivial
    have z13 : Free (@F.Some_1 .t_object_loc v4).val := assembled (k:="Some") (xs:=[v4.val]) r70 ⟨z3.1, trivial⟩
    have z14 : Free (@F.Some_1 .t_value v5).val := assembled (k:="Some") (xs:=[v5.val]) r70 ⟨z3.2.1, trivial⟩
    have z15 : Free (@F.Some_1 (.seq .t_value) v6).val := assembled (k:="Some") (xs:=[v6.val]) r70 ⟨z3.2.2.1, trivial⟩
    have z16 : Free (@F.None_0 .t_object_loc).val := assembled (k:="None") (xs:=[]) r69 trivial
    have z17 : Free (@F.object_with_details_8 v8 (@F.None_0 (.seq .t_env_loc)) (@F.None_0 (.seq .t_string)) (@F.None_0 .t_funcbody) (@F.Some_1 .t_object_loc v4) (@F.Some_1 .t_value v5) (@F.Some_1 (.seq .t_value) v6) (@F.None_0 .t_object_loc)).val := @make_object_with_details_8 v8 (@F.None_0 (.seq .t_env_loc)) (@F.None_0 (.seq .t_string)) (@F.None_0 .t_funcbody) (@F.Some_1 .t_object_loc v4) (@F.Some_1 .t_value v5) (@F.Some_1 (.seq .t_value) v6) (@F.None_0 .t_object_loc) z9 z10 z11 z12 z13 z14 z15 z16
    have z18 : Free v9.val := moved g3 z17
    have z19 : Free (@F.lit10).val := bounded_string (@F.lit10) (@total_lit10).2
    have z20 : Free (@F.object_set_class_2 v9 (@F.lit10)).val := @make_object_set_class_2 v9 (@F.lit10) z18 z19
    have z21 : Free v10.val := moved g4 z20
    have z22 : Free (@F.object_set_proto_2 v10 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0)))).val := @make_object_set_proto_2 v10 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0))) z21
    have z23 : Free v11.val := moved g5 z22
    have z24 : Free (@F.construct_after_bind_0).val := assembled (k:="construct_after_bind") (xs:=[]) r146 trivial
    have z25 : Free (@F.Some_1 .t_construct (@F.construct_after_bind_0)).val := assembled (k:="Some") (xs:=[(@F.construct_after_bind_0).val]) r70 ⟨z24, trivial⟩
    have z26 : Free (@F.call_after_bind_0).val := assembled (k:="call_after_bind") (xs:=[]) r139 trivial
    have z27 : Free (@F.Some_1 .t_call (@F.call_after_bind_0)).val := assembled (k:="Some") (xs:=[(@F.call_after_bind_0).val]) r70 ⟨z26, trivial⟩
    have z28 : Free (@F.builtin_has_instance_after_bind_0).val := assembled (k:="builtin_has_instance_after_bind") (xs:=[]) r135 trivial
    have z29 : Free (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0)).val := assembled (k:="Some") (xs:=[(@F.builtin_has_instance_after_bind_0).val]) r70 ⟨z28, trivial⟩
    have z30 : Free (@F.object_with_invokation_4 v11 (@F.Some_1 .t_construct (@F.construct_after_bind_0)) (@F.Some_1 .t_call (@F.call_after_bind_0)) (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0))).val := @make_object_with_invokation_4 v11 (@F.Some_1 .t_construct (@F.construct_after_bind_0)) (@F.Some_1 .t_call (@F.call_after_bind_0)) (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0)) z23 z25 z27 z29
    have z31 : Free v12.val := moved g6 z30
    have z32 : Free (@F.object_set_extensible_2 v12 (@F.true_0)).val := @make_object_set_extensible_2 v12 (@F.true_0) z31
    have z33 : Free v13.val := moved g7 z32
    have z34 : Free (@F.object_alloc_2 v0 v13).val := @make_object_alloc_2 v0 v13 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v13 i1 (transfer g7 (SiteModel.Rep.clean (extensibleRep v12 (@F.true_0) (transferRep g6 (invokableRep v11 (@F.Some_1 .t_construct (@F.construct_after_bind_0)) (@F.Some_1 .t_call (@F.call_after_bind_0)) (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0)) (transferRep g5 (prototypeRep v10 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0))) (transferRep g4 (classRep v9 (@F.lit10) (transferRep g3 (detailsRep v8 (@F.None_0 (.seq .t_env_loc)) (@F.None_0 (.seq .t_string)) (@F.None_0 .t_funcbody) (@F.Some_1 .t_object_loc v4) (@F.Some_1 .t_value v5) (@F.Some_1 (.seq .t_value) v6) (@F.None_0 .t_object_loc) (transferRep g2 (getRep v7 (@F.builtin_get_function_0) (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2 (@total_lit12).2)) (@total_builtin_get_function_0).2)) (@total_None_0 (.seq .t_env_loc)).2 (@total_None_0 (.seq .t_string)).2 (@total_None_0 .t_funcbody).2 (@total_Some_1 .t_object_loc v4 (Witness.total v4 rfl)).2 (@total_Some_1 .t_value v5 (first (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3)))).2 (@total_Some_1 (.seq .t_value) v6 (first (rest (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3))))).2 (@total_None_0 .t_object_loc).2)) (@total_lit10).2)) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0)) (@total_prealloc_function_proto_0).2).2)) (@total_Some_1 .t_construct (@F.construct_after_bind_0) (@total_construct_after_bind_0).2).2 (@total_Some_1 .t_call (@F.call_after_bind_0) (@total_call_after_bind_0).2).2 (@total_Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0) (@total_builtin_has_instance_after_bind_0).2).2)) (@total_true_0).2))) w_0_0 w_0_1 w_0_2 w_0_3).2) before.1 z33
    have z35 : Free (@F.sym42 .t_object_loc .t_state v3 v1).val := moved g8 z34
    have z36 : FreeList [v3.val,v1.val] := projected (k:=",") (xs:=[v3.val,v1.val]) r42 (transfer g8 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v13 i1 (transfer g7 (SiteModel.Rep.clean (extensibleRep v12 (@F.true_0) (transferRep g6 (invokableRep v11 (@F.Some_1 .t_construct (@F.construct_after_bind_0)) (@F.Some_1 .t_call (@F.call_after_bind_0)) (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0)) (transferRep g5 (prototypeRep v10 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0))) (transferRep g4 (classRep v9 (@F.lit10) (transferRep g3 (detailsRep v8 (@F.None_0 (.seq .t_env_loc)) (@F.None_0 (.seq .t_string)) (@F.None_0 .t_funcbody) (@F.Some_1 .t_object_loc v4) (@F.Some_1 .t_value v5) (@F.Some_1 (.seq .t_value) v6) (@F.None_0 .t_object_loc) (transferRep g2 (getRep v7 (@F.builtin_get_function_0) (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2 (@total_lit12).2)) (@total_builtin_get_function_0).2)) (@total_None_0 (.seq .t_env_loc)).2 (@total_None_0 (.seq .t_string)).2 (@total_None_0 .t_funcbody).2 (@total_Some_1 .t_object_loc v4 (Witness.total v4 rfl)).2 (@total_Some_1 .t_value v5 (first (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3)))).2 (@total_Some_1 (.seq .t_value) v6 (first (rest (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3))))).2 (@total_None_0 .t_object_loc).2)) (@total_lit10).2)) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0)) (@total_prealloc_function_proto_0).2).2)) (@total_Some_1 .t_construct (@F.construct_after_bind_0) (@total_construct_after_bind_0).2).2 (@total_Some_1 .t_call (@F.call_after_bind_0) (@total_call_after_bind_0).2).2 (@total_Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0) (@total_builtin_has_instance_after_bind_0).2).2)) (@total_true_0).2))) w_0_0 w_0_1 w_0_2 w_0_3).2)) z35
    have z37 : Free (@F.value_object_1 v4).val := @make_value_object_1 v4 z3.1
    have z38 : Free (@F.spec_function_proto_bind_2_3 v3 (@F.value_object_1 v4) v6).val := assembled (k:="spec_function_proto_bind_2") (xs:=[v3.val,(@F.value_object_1 v4).val,v6.val]) r752 ⟨z36.1, z37, z3.2.2.1, trivial⟩
    have h9 : Ready (.expr v1 v2 (F.spec_function_proto_bind_2_3 v3 v4 v6) v14) := ⟨⟨(first (rest (inputs "," [v3.val,v1.val] (transfer g8 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3⟩ := shapeState v0 (Stored.stateFits v0 i1); exact (@total_object_alloc_2 v0 v13 i1 (transfer g7 (SiteModel.Rep.clean (extensibleRep v12 (@F.true_0) (transferRep g6 (invokableRep v11 (@F.Some_1 .t_construct (@F.construct_after_bind_0)) (@F.Some_1 .t_call (@F.call_after_bind_0)) (@F.Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0)) (transferRep g5 (prototypeRep v10 (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0))) (transferRep g4 (classRep v9 (@F.lit10) (transferRep g3 (detailsRep v8 (@F.None_0 (.seq .t_env_loc)) (@F.None_0 (.seq .t_string)) (@F.None_0 .t_funcbody) (@F.Some_1 .t_object_loc v4) (@F.Some_1 .t_value v5) (@F.Some_1 (.seq .t_value) v6) (@F.None_0 .t_object_loc) (transferRep g2 (getRep v7 (@F.builtin_get_function_0) (transferRep g1 (newRep (@F.value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0))) (@F.lit12) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_object_proto_0)) (@total_prealloc_object_proto_0).2).2 (@total_lit12).2)) (@total_builtin_get_function_0).2)) (@total_None_0 (.seq .t_env_loc)).2 (@total_None_0 (.seq .t_string)).2 (@total_None_0 .t_funcbody).2 (@total_Some_1 .t_object_loc v4 (Witness.total v4 rfl)).2 (@total_Some_1 .t_value v5 (first (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3)))).2 (@total_Some_1 (.seq .t_value) v6 (first (rest (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3))))).2 (@total_None_0 .t_object_loc).2)) (@total_lit10).2)) (@total_value_object_1 (show E .t_object_loc from (@F.prealloc_function_proto_0)) (@total_prealloc_function_proto_0).2).2)) (@total_Some_1 .t_construct (@F.construct_after_bind_0) (@total_construct_after_bind_0).2).2 (@total_Some_1 .t_call (@F.call_after_bind_0) (@total_call_after_bind_0).2).2 (@total_Some_1 .t_builtin_has_instance (@F.builtin_has_instance_after_bind_0) (@total_builtin_has_instance_after_bind_0).2).2)) (@total_true_0).2))) w_0_0 w_0_1 w_0_2 w_0_3).2))))), i2, (@total_spec_function_proto_bind_2_3 v3 (@F.value_object_1 v4) v6 (Witness.total v3 rfl) (@total_value_object_1 v4 (Witness.total v4 rfl)).2 (first (rest (rest (inputs "spec_function_proto_bind_1" [v4.val,v5.val,v6.val] i3))))).2⟩, ⟨z36.2.1, before.2.1, z38⟩⟩
    have d9 : v14.val.ok = true := (firstChild prior h9).1
    have z41 : Free v14.val := (firstChild prior h9).2
    exact ⟨⟨d9, z41⟩, oneMore h9⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_2_3 v2 (@F.value_object_1 v3) v4).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,(@F.value_object_1 v3).val,v4.val] := projected (k:="spec_function_proto_bind_2") (xs:=[v2.val,(@F.value_object_1 v3).val,v4.val]) r752 i3 before.2.2
    have z4 : Free v3.val := bounded_object_loc v3 (Witness.total v3 rfl)
    have z5 : Free (@F.spec_function_proto_bind_length_2 v3 v4).val := assembled (k:="spec_function_proto_bind_length") (xs:=[v3.val,v4.val]) r758 ⟨z4, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_function_proto_bind_length_2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_function_proto_bind_length_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_function_proto_bind_2" [v2.val,(@F.value_object_1 v3).val,v4.val] i3))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_function_proto_bind_3_2 v2 v5).val := assembled (k:="spec_function_proto_bind_3") (xs:=[v2.val,v5.val]) r753 ⟨z3.1, z8, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_function_proto_bind_3_2 v2 v5) v6) := ⟨⟨i1, i2, (@total_spec_function_proto_bind_3_2 v2 v5 (Witness.total v2 rfl) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z12 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_3_2 v3 (@F.ret_2 .t_int v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_int v1 v4).val] := projected (k:="spec_function_proto_bind_3") (xs:=[v3.val,(@F.ret_2 .t_int v1 v4).val]) r753 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_int v1 v4 (first (rest (inputs "spec_function_proto_bind_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))) z3.2.1
    have z5 : Free (@F.spec_function_proto_bind_4_2 v3 v4).val := assembled (k:="spec_function_proto_bind_4") (xs:=[v3.val,v4.val]) r754 ⟨z3.1, z4.2.1, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_function_proto_bind_4_2 v3 v4) v5) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_bind_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))), i2, (@total_spec_function_proto_bind_4_2 v3 v4 (Witness.total v3 rfl) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_function_proto_bind_3" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))))).2⟩, ⟨z4.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 g2 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_4_2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val] := projected (k:="spec_function_proto_bind_4") (xs:=[v3.val,v4.val]) r754 i3 before.2.2
    have z4 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) (first (inputs "value_prim" [(@F.prim_number_1 (@F.JsNumber_of_int_1 v4)).val] (first (inputs "attributes_data_intro" [(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val,(@F.false_0).val,(@F.false_0).val,(@F.false_0).val] (first (inputs "attributes_data_of" [(@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.false_0) (@F.false_0) (@F.false_0)).val] (transfer g1.symm (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,v5.val,v1.val] (positive g2)))))))))))))
    have z5 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4)) z4
    have z6 : Free (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.false_0) (@F.false_0) (@F.false_0)).val := @make_attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.false_0) (@F.false_0) (@F.false_0) (first (inputs "attributes_data_of" [(@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.false_0) (@F.false_0) (@F.false_0)).val] (transfer g1.symm (first (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,v5.val,v1.val] (positive g2))))))))) z5
    have z7 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.false_0) (@F.false_0) (@F.false_0))).val := @make_attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 v4))) (@F.false_0) (@F.false_0) (@F.false_0)) z6
    have z8 : Free v5.val := moved g1 z7
    have z9 : Free v1.val := written v0 v3 (@F.lit27) v5 v1 g2 before.1 z8
    have z10 : Free (@F.spec_function_proto_bind_5_1 v3).val := assembled (k:="spec_function_proto_bind_5") (xs:=[v3.val]) r755 ⟨z3.1, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_function_proto_bind_5_1 v3) v6) := ⟨⟨(first (rest (rest (rest (rest (inputs "object_set_property" [v0.val,v3.val,(@F.lit27).val,v5.val,v1.val] (positive g2))))))), i2, (@total_spec_function_proto_bind_5_1 v3 (Witness.total v3 rfl)).2⟩, ⟨z9, before.2.1, z10⟩⟩
    have d3 : v6.val.ok = true := (firstChild prior h3).1
    have z13 : Free v6.val := (firstChild prior h3).2
    exact ⟨⟨d3, z13⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 g1 g2 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z3 : FreeList [v2.val] := projected (k:="spec_function_proto_bind_5") (xs:=[v2.val]) r755 (@total_spec_function_proto_bind_5_1 v2 (Witness.total v2 rfl)).2 before.2.2
    have z7 : Free (@F.attributes_accessor_intro_4 v5 v5 (@F.false_0) (@F.false_0)).val := bounded_attributes_accessor (@F.attributes_accessor_intro_4 v5 v5 (@F.false_0) (@F.false_0)) (strict_accessor_site v5 g1).2
    have z8 : Free (@F.attributes_accessor_of_1 (@F.attributes_accessor_intro_4 v5 v5 (@F.false_0) (@F.false_0))).val := @make_attributes_accessor_of_1 (@F.attributes_accessor_intro_4 v5 v5 (@F.false_0) (@F.false_0)) z7
    have z9 : Free v6.val := moved g2 z8
    have z10 : Free (@F.lit21).val := bounded_string (@F.lit21) (@total_lit21).2
    have z11 : Free (@F.descriptor_of_attributes_1 v6).val := @make_descriptor_of_attributes_1 v6 (SiteModel.Rep.clean (description v6 (transferRep g2 (strictField v5 g1)))) z9
    have z12 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z13 : Free (@F.spec_object_define_own_prop_4 v2 (@F.lit21) (@F.descriptor_of_attributes_1 v6) (@F.false_0)).val := assembled (k:="spec_object_define_own_prop") (xs:=[v2.val,(@F.lit21).val,(@F.descriptor_of_attributes_1 v6).val,(@F.false_0).val]) r788 ⟨z3.1, z10, z11, z12, trivial⟩
    have h3 : Ready (.expr v0 v1 (F.spec_object_define_own_prop_4 v2 (F.lit21) v6 (F.false_0)) v4) := ⟨⟨i1, i2, (@total_spec_object_define_own_prop_4 v2 (@F.lit21) (@F.descriptor_of_attributes_1 v6) (@F.false_0) (Witness.total v2 rfl) (@total_lit21).2 (SiteModel.Rep.clean (description v6 (transferRep g2 (strictField v5 g1)))) (@total_false_0).2).2⟩, ⟨before.1, before.2.1, z13⟩⟩
    have d3 : v4.val.ok = true := (firstChild prior h3).1
    have z16 : Free v4.val := (firstChild prior h3).2
    have z17 : Free (@F.spec_function_proto_bind_6_2 v2 v4).val := assembled (k:="spec_function_proto_bind_6") (xs:=[v2.val,v4.val]) r756 ⟨z3.1, z16, trivial⟩
    have h4 : Ready (.expr v0 v1 (F.spec_function_proto_bind_6_2 v2 v4) v3) := ⟨⟨i1, i2, (@total_spec_function_proto_bind_6_2 v2 v4 (Witness.total v2 rfl) d3).2⟩, ⟨before.1, before.2.1, z17⟩⟩
    have d4 : v3.val.ok = true := (later prior h4).1
    have z20 : Free v3.val := (later prior h4).2
    exact ⟨⟨d4, z20⟩, twoMore h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_function_proto_bind_6_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] := projected (k:="spec_function_proto_bind_6") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val]) r756 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))) (first (rest (inputs "spec_function_proto_bind_6" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] i3))) z3.2.1
    have z11 : Free (@F.attributes_accessor_intro_4 v6 v6 (@F.false_0) (@F.false_0)).val := bounded_attributes_accessor (@F.attributes_accessor_intro_4 v6 v6 (@F.false_0) (@F.false_0)) (strict_accessor_site v6 g1).2
    have z12 : Free (@F.attributes_accessor_of_1 (@F.attributes_accessor_intro_4 v6 v6 (@F.false_0) (@F.false_0))).val := @make_attributes_accessor_of_1 (@F.attributes_accessor_intro_4 v6 v6 (@F.false_0) (@F.false_0)) z11
    have z13 : Free v7.val := moved g2 z12
    have z14 : Free (@F.lit19).val := bounded_string (@F.lit19) (@total_lit19).2
    have z15 : Free (@F.descriptor_of_attributes_1 v7).val := @make_descriptor_of_attributes_1 v7 (SiteModel.Rep.clean (description v7 (transferRep g2 (strictField v6 g1)))) z13
    have z16 : Free (@F.false_0).val := bounded_bool (@F.false_0) (@total_false_0).2
    have z17 : Free (@F.spec_object_define_own_prop_4 v3 (@F.lit19) (@F.descriptor_of_attributes_1 v7) (@F.false_0)).val := assembled (k:="spec_object_define_own_prop") (xs:=[v3.val,(@F.lit19).val,(@F.descriptor_of_attributes_1 v7).val,(@F.false_0).val]) r788 ⟨z3.1, z14, z15, z16, trivial⟩
    have h3 : Ready (.expr v1 v2 (F.spec_object_define_own_prop_4 v3 (F.lit19) v7 (F.false_0)) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))).val] (first (rest (inputs "spec_function_proto_bind_6" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] i3))))), i2, (@total_spec_object_define_own_prop_4 v3 (@F.lit19) (@F.descriptor_of_attributes_1 v7) (@F.false_0) (Witness.total v3 rfl) (@total_lit19).2 (SiteModel.Rep.clean (description v7 (transferRep g2 (strictField v6 g1)))) (@total_false_0).2).2⟩, ⟨z4.1, before.2.1, z17⟩⟩
    have d3 : v5.val.ok = true := (firstChild prior h3).1
    have z20 : Free v5.val := (firstChild prior h3).2
    have z21 : Free (@F.spec_function_proto_bind_7_2 v3 v5).val := assembled (k:="spec_function_proto_bind_7") (xs:=[v3.val,v5.val]) r757 ⟨z3.1, z20, trivial⟩
    have h4 : Ready (.expr v1 v2 (F.spec_function_proto_bind_7_2 v3 v5) v4) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8)))).val] (first (rest (inputs "spec_function_proto_bind_6" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v8))))).val] i3))))), i2, (@total_spec_function_proto_bind_7_2 v3 v5 (Witness.total v3 rfl) d3).2⟩, ⟨z4.1, before.2.1, z21⟩⟩
    have d4 : v4.val.ok = true := (later prior h4).1
    have z24 : Free v4.val := (later prior h4).2
    exact ⟨⟨d4, z24⟩, twoMore h3 h4⟩)
  (fun _v0 v1 _v2 v3 v4 entry before _prior => by
    have i3 : (@F.spec_function_proto_bind_7_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] := projected (k:="spec_function_proto_bind_7") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val]) r757 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))) (first (rest (inputs "spec_function_proto_bind_7" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))) z3.2.1
    have z8 : Free (@F.value_object_1 v3).val := @make_value_object_1 v3 z3.1
    have z9 : Free (@F.resvalue_value_1 (@F.value_object_1 v3)).val := @make_resvalue_value_1 (@F.value_object_1 v3) z8
    have z10 : Free (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))).val := @make_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) z9
    have z11 : Free (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)))).val := @make_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) z4.1 z10
    exact ⟨⟨(@total_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3))) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4)))).val] (first (rest (inputs "spec_function_proto_bind_7" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v4))))).val] i3))))) (@total_res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v3)) (@total_resvalue_value_1 (@F.value_object_1 v3) (@total_value_object_1 v3 (Witness.total v3 rfl)).2).2).2).2, z11⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 g1 g2 g3 g4 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_call_1_4 (@F.call_after_bind_0) v2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.call_after_bind_0).val,v2.val,v3.val,v4.val] := projected (k:="spec_call_1") (xs:=[(@F.call_after_bind_0).val,v2.val,v3.val,v4.val]) r544 i3 before.2.2
    have z4 : Free (@F.Some_1 (.seq .t_value) v6).val := objectMethod (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v6) g1 before.1
    have z5 : FreeList [v6.val] := projected (k:="Some") (xs:=[v6.val]) r70 (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v6).val] (positive g1)))))) z4
    have z6 : Free (@F.Some_1 .t_value v7).val := objectMethod (@F.object_bound_this__0) v0 v2 (@F.Some_1 .t_value v7) g2 before.1
    have z7 : FreeList [v7.val] := projected (k:="Some") (xs:=[v7.val]) r70 (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_this__0).val,v0.val,v2.val,(@F.Some_1 .t_value v7).val] (positive g2)))))) z6
    have z8 : Free (@F.Some_1 .t_object_loc v8).val := objectMethod (@F.object_target_function__0) v0 v2 (@F.Some_1 .t_object_loc v8) g3 before.1
    have z9 : FreeList [v8.val] := projected (k:="Some") (xs:=[v8.val]) r70 (@total_Some_1 .t_object_loc v8 (Witness.total v8 rfl)).2 z8
    have z10 : Free (@F.LibList_append_2 .t_value v6 v4).val := @make_LibList_append_2 .t_value v6 v4 rfl (Stored.appendValues v6 v4 (first (inputs "Some" [v6.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v6).val] (positive g1)))))))) (first (rest (rest (rest (inputs "spec_call_1" [(@F.call_after_bind_0).val,v2.val,v3.val,v4.val] i3)))))).2 z5.1 z3.2.2.2.1
    have z11 : Free v9.val := moved g4 z10
    have z12 : Free (@F.spec_call_3 v8 v7 v9).val := assembled (k:="spec_call") (xs:=[v8.val,v7.val,v9.val]) r543 ⟨z9.1, z7.1, z11, trivial⟩
    have h5 : Ready (.expr v0 v1 (F.spec_call_3 v8 v7 v9) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_bound_this__0).val,v0.val,v2.val,(@F.Some_1 .t_value v7).val] (positive g2)))), i2, (@total_spec_call_3 v8 v7 v9 (Witness.total v8 rfl) (first (inputs "Some" [v7.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_this__0).val,v0.val,v2.val,(@F.Some_1 .t_value v7).val] (positive g2)))))))) (transfer g4 (Stored.appendValues v6 v4 (first (inputs "Some" [v6.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v6).val] (positive g1)))))))) (first (rest (rest (rest (inputs "spec_call_1" [(@F.call_after_bind_0).val,v2.val,v3.val,v4.val] i3)))))).2)).2⟩, ⟨before.1, before.2.1, z12⟩⟩
    have d5 : v5.val.ok = true := (firstChild prior h5).1
    have z15 : Free v5.val := (firstChild prior h5).2
    exact ⟨⟨d5, z15⟩, oneMore h5⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_1_3 (@F.construct_after_bind_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.construct_after_bind_0).val,v2.val,v3.val] := projected (k:="spec_construct_1") (xs:=[(@F.construct_after_bind_0).val,v2.val,v3.val]) r659 i3 before.2.2
    have z4 : Free (@F.Some_1 .t_object_loc v5).val := objectMethod (@F.object_target_function__0) v0 v2 (@F.Some_1 .t_object_loc v5) g1 before.1
    have z5 : FreeList [v5.val] := projected (k:="Some") (xs:=[v5.val]) r70 (@total_Some_1 .t_object_loc v5 (Witness.total v5 rfl)).2 z4
    have z6 : Free (@F.spec_construct_1_after_bind_3 v2 v3 v5).val := assembled (k:="spec_construct_1_after_bind") (xs:=[v2.val,v3.val,v5.val]) r660 ⟨z3.2.1, z3.2.2.1, z5.1, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_construct_1_after_bind_3 v2 v3 v5) v4) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_target_function__0).val,v0.val,v2.val,(@F.Some_1 .t_object_loc v5).val] (positive g1)))), i2, (@total_spec_construct_1_after_bind_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_construct_1" [(@F.construct_after_bind_0).val,v2.val,v3.val] i3)))) (Witness.total v5 rfl)).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z9 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 g3 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_construct_1_after_bind_3 v2 v3 v6).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,v6.val] := projected (k:="spec_construct_1_after_bind") (xs:=[v2.val,v3.val,v6.val]) r660 i3 before.2.2
    have z4 : Free (@F.Some_1 .t_construct v4).val := objectMethod (@F.object_construct__0) v0 v6 (@F.Some_1 .t_construct v4) g1 before.1
    have z5 : FreeList [v4.val] := projected (k:="Some") (xs:=[v4.val]) r70 (@total_Some_1 .t_construct v4 (Witness.total v4 rfl)).2 z4
    have z6 : Free (@F.Some_1 (.seq .t_value) v7).val := objectMethod (@F.object_bound_args__0) v0 v2 (@F.Some_1 (.seq .t_value) v7) g2 before.1
    have z7 : FreeList [v7.val] := projected (k:="Some") (xs:=[v7.val]) r70 (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v7).val] (positive g2)))))) z6
    have z8 : Free (@F.LibList_append_2 .t_value v7 v3).val := @make_LibList_append_2 .t_value v7 v3 rfl (Stored.appendValues v7 v3 (first (inputs "Some" [v7.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v7).val] (positive g2)))))))) (first (rest (inputs "spec_construct_1_after_bind" [v2.val,v3.val,v6.val] i3)))).2 z7.1 z3.2.1
    have z9 : Free v8.val := moved g3 z8
    have z10 : Free (@F.spec_construct_1_3 v4 v6 v8).val := assembled (k:="spec_construct_1") (xs:=[v4.val,v6.val,v8.val]) r659 ⟨z5.1, z3.2.2.1, z9, trivial⟩
    have h4 : Ready (.expr v0 v1 (F.spec_construct_1_3 v4 v6 v8) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_construct__0).val,v0.val,v6.val,(@F.Some_1 .t_construct v4).val] (positive g1)))), i2, (@total_spec_construct_1_3 v4 v6 v8 (Witness.total v4 rfl) (Witness.total v6 rfl) (transfer g3 (Stored.appendValues v7 v3 (first (inputs "Some" [v7.val] (first (rest (rest (rest (inputs "object_method" [(@F.object_bound_args__0).val,v0.val,v2.val,(@F.Some_1 (.seq .t_value) v7).val] (positive g2)))))))) (first (rest (inputs "spec_construct_1_after_bind" [v2.val,v3.val,v6.val] i3)))).2)).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d4 : v5.val.ok = true := (firstChild prior h4).1
    have z13 : Free v5.val := (firstChild prior h4).2
    exact ⟨⟨d4, z13⟩, oneMore h4⟩)
  (fun v0 v1 _v2 _v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have z5 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z6 : Free (@F.spec_error_1 (@F.native_error_type_0)).val := assembled (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 ⟨z5, trivial⟩
    have h2 : Ready (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_construct__0).val,v0.val,v4.val,(@F.None_0 .t_construct).val] (positive g1)))), i2, (@total_spec_error_1 (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z9 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_has_instance_1_3 (@F.builtin_has_instance_after_bind_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_has_instance_after_bind_0).val,v2.val,v3.val] := projected (k:="spec_object_has_instance_1") (xs:=[(@F.builtin_has_instance_after_bind_0).val,v2.val,v3.val]) r840 i3 before.2.2
    have z4 : Free (@F.spec_function_has_instance_after_bind_1_2 v2 v3).val := assembled (k:="spec_function_has_instance_after_bind_1") (xs:=[v2.val,v3.val]) r741 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_function_has_instance_after_bind_1_2 v2 v3) v4) := ⟨⟨i1, i2, (@total_spec_function_has_instance_after_bind_1_2 v2 v3 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_has_instance_1" [(@F.builtin_has_instance_after_bind_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z4⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z7 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z7⟩, oneMore h1⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
