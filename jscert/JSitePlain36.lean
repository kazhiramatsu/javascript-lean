import JSitePlainTransfer

namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Total Total.Site Objects Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem transferFamily36 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family36 cfg g xs) : Transfer g xs :=
  Execution.Family36.rec (motive := fun g xs _ => Transfer g xs)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_4a_2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val] := projected (k:="spec_to_descriptor_4a") (xs:=[v3.val,v4.val]) r875 i3 before.2.2
    have z4 : Free (@F.lit35).val := bounded_string (@F.lit35) (@total_lit35).2
    have z5 : Free (@F.spec_object_has_prop_2 v3 (@F.lit35)).val := assembled (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit35).val]) r841 ⟨z3.1, z4, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit35)) v2) := ⟨⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit35) (Witness.total v3 rfl) (@total_lit35).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v2.val.ok = true := (firstChild prior h1).1
    have z8 : Free v2.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_to_descriptor_4b_3 v2 v3 v4).val := assembled (k:="spec_to_descriptor_4b") (xs:=[v2.val,v3.val,v4.val]) r876 ⟨z8, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_descriptor_4b_3 v2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_to_descriptor_4b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_4a" [v3.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] := projected (k:="spec_to_descriptor_4b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r876 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)) z3.1
    have z8 : Free (@F.spec_to_descriptor_5a_2 v3 v4).val := assembled (k:="spec_to_descriptor_5a") (xs:=[v3.val,v4.val]) r878 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_5a_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z11 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_4b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] := projected (k:="spec_to_descriptor_4b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r876 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)) z3.1
    have z8 : Free (@F.lit35).val := bounded_string (@F.lit35) (@total_lit35).2
    have z9 : Free (@F.spec_object_get_2 v4 (@F.lit35)).val := assembled (k:="spec_object_get") (xs:=[v4.val,(@F.lit35).val]) r828 ⟨z3.2.1, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit35)) v3) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit35) (Witness.total v4 rfl) (@total_lit35).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z12 : Free v3.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_to_descriptor_4c_3 v3 v4 v5).val := assembled (k:="spec_to_descriptor_4c") (xs:=[v3.val,v4.val,v5.val]) r877 ⟨z12, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_to_descriptor_4c_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_4c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_4b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z16 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 v8 g1 g2 entry before prior => by
    have scope : Visible.Scope (.spec v0 v2 (F.spec_to_descriptor_4c_3 (F.out_ter_2 v1 v4) v3 v6) v8) := before_scope before
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_4c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v6).val.ok = true := entry.2.2
    have z4 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] := projected (k:="spec_to_descriptor_4c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val]) r877 i3 before.2.2
    have z5 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)) z4.1
    have z10 : Free (@F.descriptor_with_writable_2 v6 (@F.Some_1 .t_bool v5)).val := @make_descriptor_with_writable_2 v6 (@F.Some_1 .t_bool v5) (updateWritable v6 v5 (first (rest (rest (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))) (transferRep g1 (Visible.convert v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))))))))) (scope i3 rfl v1 v4 v3 v6 (.inr (.inr rfl)))))).2 z4.2.2.1
    have z11 : Free v7.val := moved g2 z10
    have z12 : Free (@F.spec_to_descriptor_5a_2 v3 v7).val := assembled (k:="spec_to_descriptor_5a") (xs:=[v3.val,v7.val]) r878 ⟨z4.2.1, z11, trivial⟩
    have h3 : Ready (.spec v1 v2 (F.spec_to_descriptor_5a_2 v3 v7) v8) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))), i2, (@total_spec_to_descriptor_5a_2 v3 v7 (Witness.total v3 rfl) (transfer g2 (updateWritable v6 v5 (first (rest (rest (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3)))) (transferRep g1 (Visible.convert v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_4c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v6.val] i3))))))))) (scope i3 rfl v1 v4 v3 v6 (.inr (.inr rfl)))))).2)).2⟩, ⟨z5.1, before.2.1, z12⟩⟩
    have d3 : v8.val.ok = true := (firstChild prior h3).1
    have z15 : Free v8.val := (firstChild prior h3).2
    exact ⟨⟨d3, z15⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_5a_2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val] := projected (k:="spec_to_descriptor_5a") (xs:=[v3.val,v4.val]) r878 i3 before.2.2
    have z4 : Free (@F.lit25).val := bounded_string (@F.lit25) (@total_lit25).2
    have z5 : Free (@F.spec_object_has_prop_2 v3 (@F.lit25)).val := assembled (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit25).val]) r841 ⟨z3.1, z4, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit25)) v2) := ⟨⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit25) (Witness.total v3 rfl) (@total_lit25).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v2.val.ok = true := (firstChild prior h1).1
    have z8 : Free v2.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_to_descriptor_5b_3 v2 v3 v4).val := assembled (k:="spec_to_descriptor_5b") (xs:=[v2.val,v3.val,v4.val]) r879 ⟨z8, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_descriptor_5b_3 v2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_to_descriptor_5b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_5a" [v3.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] := projected (k:="spec_to_descriptor_5b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r879 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)) z3.1
    have z8 : Free (@F.spec_to_descriptor_6a_2 v3 v4).val := assembled (k:="spec_to_descriptor_6a") (xs:=[v3.val,v4.val]) r881 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_6a_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z11 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_5b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] := projected (k:="spec_to_descriptor_5b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r879 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)) z3.1
    have z8 : Free (@F.lit25).val := bounded_string (@F.lit25) (@total_lit25).2
    have z9 : Free (@F.spec_object_get_2 v4 (@F.lit25)).val := assembled (k:="spec_object_get") (xs:=[v4.val,(@F.lit25).val]) r828 ⟨z3.2.1, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit25)) v3) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit25) (Witness.total v4 rfl) (@total_lit25).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z12 : Free v3.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_to_descriptor_5c_3 v3 v4 v5).val := assembled (k:="spec_to_descriptor_5c") (xs:=[v3.val,v4.val,v5.val]) r880 ⟨z12, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_to_descriptor_5c_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_5c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_5b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z16 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_5c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] := projected (k:="spec_to_descriptor_5c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val]) r880 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)) z3.1
    have z9 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z10 : Free (@F.spec_error_spec_1 .t_descriptor (@F.native_error_type_0)).val := assembled (k:="spec_error_spec") (xs:=[(@F.native_error_type_0).val]) r722 ⟨z9, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6) := ⟨⟨(first (inputs "is_callable" [v1.val,v4.val] (transfer g1.1 (@total_false_0).2))), i2, (@total_spec_error_spec_1 .t_descriptor (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z13 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z13⟩, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_5c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] := projected (k:="spec_to_descriptor_5c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val]) r880 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)) z3.1
    have z7 : Free (@F.descriptor_with_get_2 v5 (@F.Some_1 .t_value v4)).val := @make_descriptor_with_get_2 v5 (@F.Some_1 .t_value v4) (updateGet v1 v4 v5 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))))))))) (first (rest (rest (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) g1).2 z3.2.2.1
    have z8 : Free v6.val := moved g2 z7
    have z9 : Free (@F.spec_to_descriptor_6a_2 v3 v6).val := assembled (k:="spec_to_descriptor_6a") (xs:=[v3.val,v6.val]) r881 ⟨z3.2.1, z8, trivial⟩
    have h3 : Ready (.spec v1 v2 (F.spec_to_descriptor_6a_2 v3 v6) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_6a_2 v3 v6 (Witness.total v3 rfl) (transfer g2 (updateGet v1 v4 v5 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))))))))) (first (rest (rest (inputs "spec_to_descriptor_5c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) g1).2)).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d3 : v7.val.ok = true := (firstChild prior h3).1
    have z12 : Free v7.val := (firstChild prior h3).2
    exact ⟨⟨d3, z12⟩, oneMore h3⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_6a_2 v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val] := projected (k:="spec_to_descriptor_6a") (xs:=[v3.val,v4.val]) r881 i3 before.2.2
    have z4 : Free (@F.lit32).val := bounded_string (@F.lit32) (@total_lit32).2
    have z5 : Free (@F.spec_object_has_prop_2 v3 (@F.lit32)).val := assembled (k:="spec_object_has_prop") (xs:=[v3.val,(@F.lit32).val]) r841 ⟨z3.1, z4, trivial⟩
    have h1 : Ready (.expr v0 v1 (F.spec_object_has_prop_2 v3 (F.lit32)) v2) := ⟨⟨i1, i2, (@total_spec_object_has_prop_2 v3 (@F.lit32) (Witness.total v3 rfl) (@total_lit32).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v2.val.ok = true := (firstChild prior h1).1
    have z8 : Free v2.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_to_descriptor_6b_3 v2 v3 v4).val := assembled (k:="spec_to_descriptor_6b") (xs:=[v2.val,v3.val,v4.val]) r882 ⟨z8, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_to_descriptor_6b_3 v2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_to_descriptor_6b_3 v2 v3 v4 d1 (Witness.total v3 rfl) (first (rest (inputs "spec_to_descriptor_6a" [v3.val,v4.val] i3)))).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z12 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))) v3 v4).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] := projected (k:="spec_to_descriptor_6b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val]) r882 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))) (first (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)) z3.1
    have z8 : Free (@F.spec_to_descriptor_7_2 v3 v4).val := assembled (k:="spec_to_descriptor_7") (xs:=[v3.val,v4.val]) r884 ⟨z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v4) v5) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0))))).val] (first (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3)))), i2, (@total_spec_to_descriptor_7_2 v3 v4 (Witness.total v3 rfl) (first (rest (rest (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.false_0)))))).val,v3.val,v4.val] i3))))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z11 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z11⟩, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_6b_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] := projected (k:="spec_to_descriptor_6b") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val]) r882 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) (first (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)) z3.1
    have z8 : Free (@F.lit32).val := bounded_string (@F.lit32) (@total_lit32).2
    have z9 : Free (@F.spec_object_get_2 v4 (@F.lit32)).val := assembled (k:="spec_object_get") (xs:=[v4.val,(@F.lit32).val]) r828 ⟨z3.2.1, z8, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_object_get_2 v4 (F.lit32)) v3) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_object_get_2 v4 (@F.lit32) (Witness.total v4 rfl) (@total_lit32).2).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z12 : Free v3.val := (firstChild prior h1).2
    have z13 : Free (@F.spec_to_descriptor_6c_3 v3 v4 v5).val := assembled (k:="spec_to_descriptor_6c") (xs:=[v3.val,v4.val,v5.val]) r883 ⟨z12, z3.2.1, z3.2.2.1, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_to_descriptor_6c_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))).val] (first (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_6c_3 v3 v4 v5 d1 (Witness.total v4 rfl) (first (rest (rest (inputs "spec_to_descriptor_6b" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0)))))).val,v4.val,v5.val] i3))))).2⟩, ⟨z4.1, before.2.1, z13⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z16 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z16⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_6c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] := projected (k:="spec_to_descriptor_6c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val]) r883 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)) z3.1
    have z9 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z10 : Free (@F.spec_error_spec_1 .t_descriptor (@F.native_error_type_0)).val := assembled (k:="spec_error_spec") (xs:=[(@F.native_error_type_0).val]) r722 ⟨z9, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_error_spec_1 (F.native_error_type_0)) v6) := ⟨⟨(first (inputs "is_callable" [v1.val,v4.val] (transfer g1.1 (@total_false_0).2))), i2, (@total_spec_error_spec_1 .t_descriptor (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨z4.1, before.2.1, z10⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z13 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z13⟩, oneMore h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 g1 g2 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_to_descriptor_6c_3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))) v3 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] := projected (k:="spec_to_descriptor_6c") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val]) r883 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)) z3.1
    have z7 : Free (@F.descriptor_with_set_2 v5 (@F.Some_1 .t_value v4)).val := @make_descriptor_with_set_2 v5 (@F.Some_1 .t_value v4) (updateSet v1 v4 v5 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))))))))) (first (rest (rest (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) g1).2 z3.2.2.1
    have z8 : Free v6.val := moved g2 z7
    have z9 : Free (@F.spec_to_descriptor_7_2 v3 v6).val := assembled (k:="spec_to_descriptor_7") (xs:=[v3.val,v6.val]) r884 ⟨z3.2.1, z8, trivial⟩
    have h3 : Ready (.spec v1 v2 (F.spec_to_descriptor_7_2 v3 v6) v7) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))), i2, (@total_spec_to_descriptor_7_2 v3 v6 (Witness.total v3 rfl) (transfer g2 (updateSet v1 v4 v5 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3))))))))) (first (rest (rest (inputs "spec_to_descriptor_6c" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val,v3.val,v5.val] i3)))) g1).2)).2⟩, ⟨z4.1, before.2.1, z9⟩⟩
    have d3 : v7.val.ok = true := (firstChild prior h3).1
    have z12 : Free v7.val := (firstChild prior h3).2
    exact ⟨⟨d3, z12⟩, oneMore h3⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z4 : Free (@F.native_error_type_0).val := bounded_native_error (@F.native_error_type_0) (@total_native_error_type_0).2
    have z5 : Free (@F.spec_error_spec_1 .t_descriptor (@F.native_error_type_0)).val := assembled (k:="spec_error_spec") (xs:=[(@F.native_error_type_0).val]) r722 ⟨z4, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_type_0)) v4) := ⟨⟨i1, i2, (@total_spec_error_spec_1 .t_descriptor (@F.native_error_type_0) (@total_native_error_type_0).2).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z8 : Free v4.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 _v1 v2 v3 _g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_to_descriptor_7_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_to_descriptor_7") (xs:=[v2.val,v3.val]) r884 i3 before.2.2
    have z4 : Free (@F.ret_2 .t_descriptor v0 v3).val := @make_ret_2 .t_descriptor v0 v3 before.1 z3.2.1
    exact ⟨⟨(@total_ret_2 .t_descriptor v0 v3 i1 (first (rest (inputs "spec_to_descriptor_7" [v2.val,v3.val] i3)))).2, z4⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_own_prop_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_object_get_own_prop") (xs:=[v2.val,v3.val]) r832 i3 before.2.2
    have z4 : Free v4.val := objectMethod (@F.object_get_own_prop__0) v0 v2 v4 g1 before.1
    have z5 : Free (@F.spec_object_get_own_prop_1_3 v4 v2 v3).val := assembled (k:="spec_object_get_own_prop_1") (xs:=[v4.val,v2.val,v3.val]) r833 ⟨z4, z3.1, z3.2.1, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_1_3 v4 v2 v3) v5) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_get_own_prop__0).val,v0.val,v2.val,v4.val] (positive g1)))), i2, (@total_spec_object_get_own_prop_1_3 v4 v2 v3 (first (rest (rest (rest (inputs "object_method" [(@F.object_get_own_prop__0).val,v0.val,v2.val,v4.val] (positive g1)))))) (Witness.total v2 rfl) (first (rest (inputs "spec_object_get_own_prop" [v2.val,v3.val] i3)))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z8 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_default_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_get_own_prop_default_0).val,v2.val,v3.val] := projected (k:="spec_object_get_own_prop_1") (xs:=[(@F.builtin_get_own_prop_default_0).val,v2.val,v3.val]) r833 i3 before.2.2
    have z4 : Free v4.val := propertyFound v0 v2 v3 v4 g1 before.1
    have z5 : Free (@F.spec_object_get_own_prop_2_3 v2 v3 v4).val := assembled (k:="spec_object_get_own_prop_2") (xs:=[v2.val,v3.val,v4.val]) r834 ⟨z3.2.1, z3.2.2.1, z4, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_2_3 v2 v3 v4) v5) := ⟨⟨(first (inputs "object_property" [v0.val,v2.val,v3.val,v4.val] (positive g1))), i2, (@total_spec_object_get_own_prop_2_3 v2 v3 v4 (Witness.total v2 rfl) (first (rest (rest (inputs "object_property" [v0.val,v2.val,v3.val,v4.val] (positive g1))))) (first (rest (rest (rest (inputs "object_property" [v0.val,v2.val,v3.val,v4.val] (positive g1))))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d2 : v5.val.ok = true := (firstChild prior h2).1
    have z8 : Free v5.val := (firstChild prior h2).2
    exact ⟨⟨d2, z8⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.full_descriptor_undef_0).val := assembled (k:="full_descriptor_undef") (xs:=[]) r288 trivial
    have z5 : Free (@F.dret_2 v0 (@F.full_descriptor_undef_0)).val := @make_dret_2 v0 (@F.full_descriptor_undef_0) before.1 z4
    exact ⟨⟨(@total_dret_2 v0 (@F.full_descriptor_undef_0) i1 (@total_full_descriptor_undef_0).2).2, z5⟩, noMore⟩)
  (fun v0 _v1 v2 v3 v4 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_object_get_own_prop_2_3 v2 v3 (@F.Some_1 .t_attributes v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val,(@F.Some_1 .t_attributes v4).val] := projected (k:="spec_object_get_own_prop_2") (xs:=[v2.val,v3.val,(@F.Some_1 .t_attributes v4).val]) r834 i3 before.2.2
    have z4 : FreeList [v4.val] := projected (k:="Some") (xs:=[v4.val]) r70 (first (rest (rest (inputs "spec_object_get_own_prop_2" [v2.val,v3.val,(@F.Some_1 .t_attributes v4).val] i3)))) z3.2.2.1
    have z5 : Free (@F.full_descriptor_some_1 v4).val := @make_full_descriptor_some_1 v4 z4.1
    have z6 : Free (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v4)).val := @make_ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v4) before.1 z5
    exact ⟨⟨(@total_ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v4) i1 (@total_full_descriptor_some_1 v4 (first (inputs "Some" [v4.val] (first (rest (rest (inputs "spec_object_get_own_prop_2" [v2.val,v3.val,(@F.Some_1 .t_attributes v4).val] i3))))))).2).2, z6⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_args_obj_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_get_own_prop_args_obj_0).val,v2.val,v3.val] := projected (k:="spec_object_get_own_prop_1") (xs:=[(@F.builtin_get_own_prop_args_obj_0).val,v2.val,v3.val]) r833 i3 before.2.2
    have z4 : Free (@F.builtin_get_own_prop_default_0).val := assembled (k:="builtin_get_own_prop_default") (xs:=[]) r132 trivial
    have z5 : Free (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_default_0) v2 v3).val := assembled (k:="spec_object_get_own_prop_1") (xs:=[(@F.builtin_get_own_prop_default_0).val,v2.val,v3.val]) r833 ⟨z4, z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5) := ⟨⟨i1, i2, (@total_spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_default_0) v2 v3 (@total_builtin_get_own_prop_default_0).2 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_args_obj_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_args_obj_get_own_prop_1_3 v2 v3 v5).val := assembled (k:="spec_args_obj_get_own_prop_1") (xs:=[v2.val,v3.val,v5.val]) r499 ⟨z3.2.1, z3.2.2.1, z8, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_args_obj_get_own_prop_1_3 v2 v3 v5) v4) := ⟨⟨i1, i2, (@total_spec_args_obj_get_own_prop_1_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_args_obj_0).val,v2.val,v3.val] i3)))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z12 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 entry before _prior => by
    have i3 : (@F.spec_args_obj_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] := projected (k:="spec_args_obj_get_own_prop_1") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r499 i3 before.2.2
    exact ⟨⟨(first (rest (rest (inputs "spec_args_obj_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))), z3.2.2.1⟩, noMore⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 v8 g1 entry before prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_args_obj_get_own_prop_1_3 v4 v5 (@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6))).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] := projected (k:="spec_args_obj_get_own_prop_1") (xs:=[v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val]) r499 i3 before.2.2
    have z4 : FreeList [v2.val,(@F.full_descriptor_some_1 v6).val] := @expose_ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6) (first (rest (rest (inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] i3)))) z3.2.2.1
    have z6 : Free (@F.Some_1 .t_object_loc v0).val := objectMethod (@F.object_parameter_map__0) v2 v4 (@F.Some_1 .t_object_loc v0) g1 z4.1
    have z7 : FreeList [v0.val] := projected (k:="Some") (xs:=[v0.val]) r70 (@total_Some_1 .t_object_loc v0 (Witness.total v0 rfl)).2 z6
    have z8 : Free (@F.spec_object_get_own_prop_2 v0 v5).val := assembled (k:="spec_object_get_own_prop") (xs:=[v0.val,v5.val]) r832 ⟨z7.1, z3.2.1, trivial⟩
    have h2 : Ready (.spec v2 v3 (F.spec_object_get_own_prop_2 v0 v5) v8) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_parameter_map__0).val,v2.val,v4.val,(@F.Some_1 .t_object_loc v0).val] (positive g1)))), i2, (@total_spec_object_get_own_prop_2 v0 v5 (Witness.total v0 rfl) (first (rest (inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] i3)))).2⟩, ⟨z4.1, before.2.1, z8⟩⟩
    have d2 : v8.val.ok = true := (firstChild prior h2).1
    have z11 : Free v8.val := (firstChild prior h2).2
    have z12 : Free (@F.spec_args_obj_get_own_prop_2_5 v4 v5 v0 (@F.full_descriptor_some_1 v6) v8).val := assembled (k:="spec_args_obj_get_own_prop_2") (xs:=[v4.val,v5.val,v0.val,(@F.full_descriptor_some_1 v6).val,v8.val]) r500 ⟨z3.1, z3.2.1, z7.1, z4.2.1, z11, trivial⟩
    have h3 : Ready (.spec v2 v3 (F.spec_args_obj_get_own_prop_2_5 v4 v5 v0 v6 v8) v7) := ⟨⟨(first (rest (inputs "object_method" [(@F.object_parameter_map__0).val,v2.val,v4.val,(@F.Some_1 .t_object_loc v0).val] (positive g1)))), i2, (@total_spec_args_obj_get_own_prop_2_5 v4 v5 v0 (@F.full_descriptor_some_1 v6) v8 (Witness.total v4 rfl) (first (rest (inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] i3))) (Witness.total v0 rfl) (first (rest (inputs "ret" [v2.val,(@F.full_descriptor_some_1 v6).val] (first (rest (rest (inputs "spec_args_obj_get_own_prop_1" [v4.val,v5.val,(@F.ret_2 .t_full_descriptor v2 (@F.full_descriptor_some_1 v6)).val] i3))))))) d2).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d3 : v7.val.ok = true := (later prior h3).1
    have z15 : Free v7.val := (later prior h3).2
    exact ⟨⟨d3, z15⟩, twoMore h2 h3⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 v8 v9 entry before prior => by
    have i2 : v3.val.ok = true := entry.2.1
    have i3 : (@F.spec_args_obj_get_own_prop_2_5 v4 v5 v6 (@F.full_descriptor_some_1 v7) (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8))).val.ok = true := entry.2.2
    have z3 : FreeList [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] := projected (k:="spec_args_obj_get_own_prop_2") (xs:=[v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val]) r500 i3 before.2.2
    have z5 : FreeList [v1.val,(@F.full_descriptor_some_1 v8).val] := @expose_ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8) (first (rest (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)))))) z3.2.2.2.2.1
    have z7 : Free (@F.spec_object_get_2 v6 v5).val := assembled (k:="spec_object_get") (xs:=[v6.val,v5.val]) r828 ⟨z3.2.2.1, z3.2.1, trivial⟩
    have h1 : Ready (.expr v1 v3 (F.spec_object_get_2 v6 v5) v0) := ⟨⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v8).val] (first (rest (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)))))))), i2, (@total_spec_object_get_2 v6 v5 (Witness.total v6 rfl) (first (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)))).2⟩, ⟨z5.1, before.2.1, z7⟩⟩
    have d1 : v0.val.ok = true := (firstChild prior h1).1
    have z10 : Free v0.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_args_obj_get_own_prop_3_2 (@F.full_descriptor_some_1 v7) v0).val := assembled (k:="spec_args_obj_get_own_prop_3") (xs:=[(@F.full_descriptor_some_1 v7).val,v0.val]) r501 ⟨z3.2.2.2.1, z10, trivial⟩
    have h2 : Ready (.spec v1 v3 (F.spec_args_obj_get_own_prop_3_2 v7 v0) v9) := ⟨⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_some_1 v8).val] (first (rest (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3)))))))), i2, (@total_spec_args_obj_get_own_prop_3_2 (@F.full_descriptor_some_1 v7) v0 (first (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v4.val,v5.val,v6.val,(@F.full_descriptor_some_1 v7).val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v8)).val] i3))))) d1).2⟩, ⟨z5.1, before.2.1, z11⟩⟩
    have d2 : v9.val.ok = true := (later prior h2).1
    have z14 : Free v9.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  step

theorem transferFamily37 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (_table : Tables cfg) (step : Execution.Family37 cfg g xs) : Transfer g xs :=
  Execution.Family37.rec (motive := fun g xs _ => Transfer g xs)
  (fun _v0 v1 v2 v3 v4 v5 entry before prior => by
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_args_obj_get_own_prop_3_2 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)) (@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4)))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] := projected (k:="spec_args_obj_get_own_prop_3") (xs:=[(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val]) r501 i3 before.2.2
    have z6 : FreeList [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] := @expose_out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4)) (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))) z3.2.1
    have z7 : FreeList [(@F.resvalue_value_1 v4).val] := @expose_res_normal_1 (@F.resvalue_value_1 v4) (first (rest (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))) z6.2.1
    have z8 : FreeList [v4.val] := @expose_resvalue_value_1 v4 (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))))) z7.1
    have z9 : Free (@F.attributes_data_with_value_2 v2 v4).val := @make_attributes_data_with_value_2 v2 v4 (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v2 (Stored.dataFits v2 (first (inputs "attributes_data_of" [v2.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v2).val] (first (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))); obtain ⟨w_1_0, w_1_1⟩ := shapeValue v4 (Stored.valueFits v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))); exact (@total_attributes_data_with_value_2 v2 v4 (first (inputs "attributes_data_of" [v2.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v2).val] (first (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4 w_1_0 w_1_1).2) z8.1
    have z10 : Free (@F.attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4)).val := @make_attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4) z9
    have z11 : Free (@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4))).val := @make_full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4)) z10
    have z12 : Free (@F.spec_args_obj_get_own_prop_4_1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4)))).val := assembled (k:="spec_args_obj_get_own_prop_4") (xs:=[(@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4))).val]) r502 ⟨z11, trivial⟩
    have h1 : Ready (.spec v3 v1 (F.spec_args_obj_get_own_prop_4_1 (F.attributes_data_with_value_2 v2 v4)) v5) := ⟨⟨(first (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))), i2, (@total_spec_args_obj_get_own_prop_4_1 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4))) (@total_full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4)) (@total_attributes_data_of_1 (@F.attributes_data_with_value_2 v2 v4) (by obtain ⟨w_0_0, w_0_1, w_0_2, w_0_3, w_0_4⟩ := shapeData v2 (Stored.dataFits v2 (first (inputs "attributes_data_of" [v2.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v2).val] (first (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))); obtain ⟨w_1_0, w_1_1⟩ := shapeValue v4 (Stored.valueFits v4 (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3))))))))))); exact (@total_attributes_data_with_value_2 v2 v4 (first (inputs "attributes_data_of" [v2.val] (first (inputs "full_descriptor_some" [(@F.attributes_data_of_1 v2).val] (first (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))) (first (inputs "resvalue_value" [v4.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v4).val] (first (rest (inputs "out_ter" [v3.val,(@F.res_normal_1 (@F.resvalue_value_1 v4)).val] (first (rest (inputs "spec_args_obj_get_own_prop_3" [(@F.full_descriptor_some_1 (@F.attributes_data_of_1 v2)).val,(@F.out_ter_2 v3 (@F.res_normal_1 (@F.resvalue_value_1 v4))).val] i3)))))))))) w_0_0 w_0_1 w_0_2 w_0_3 w_0_4 w_1_0 w_1_1).2)).2).2).2⟩, ⟨z6.1, before.2.1, z12⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z15 : Free v5.val := (firstChild prior h1).2
    exact ⟨⟨d1, z15⟩, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_args_obj_get_own_prop_2_5 v3 v4 v5 (@F.full_descriptor_some_1 v6) (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] := projected (k:="spec_args_obj_get_own_prop_2") (xs:=[v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val]) r500 i3 before.2.2
    have z5 : FreeList [v0.val,(@F.full_descriptor_undef_0).val] := @expose_ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0) (first (rest (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] i3)))))) z3.2.2.2.2.1
    have z6 : Free (@F.spec_args_obj_get_own_prop_4_1 (@F.full_descriptor_some_1 v6)).val := assembled (k:="spec_args_obj_get_own_prop_4") (xs:=[(@F.full_descriptor_some_1 v6).val]) r502 ⟨z3.2.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v2 (F.spec_args_obj_get_own_prop_4_1 v6) v7) := ⟨⟨(first (inputs "ret" [v0.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] i3)))))))), i2, (@total_spec_args_obj_get_own_prop_4_1 (@F.full_descriptor_some_1 v6) (first (rest (rest (rest (inputs "spec_args_obj_get_own_prop_2" [v3.val,v4.val,v5.val,(@F.full_descriptor_some_1 v6).val,(@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val] i3)))))).2⟩, ⟨z5.1, before.2.1, z6⟩⟩
    have d1 : v7.val.ok = true := (firstChild prior h1).1
    have z9 : Free v7.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_args_obj_get_own_prop_4_1 (@F.full_descriptor_some_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.full_descriptor_some_1 v2).val] := projected (k:="spec_args_obj_get_own_prop_4") (xs:=[(@F.full_descriptor_some_1 v2).val]) r502 i3 before.2.2
    have z5 : Free (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v2)).val := @make_ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v2) before.1 z3.1
    exact ⟨⟨(@total_ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 v2) i1 (first (inputs "spec_args_obj_get_own_prop_4" [(@F.full_descriptor_some_1 v2).val] i3))).2, z5⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_string_0) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.builtin_get_own_prop_string_0).val,v2.val,v3.val] := projected (k:="spec_object_get_own_prop_1") (xs:=[(@F.builtin_get_own_prop_string_0).val,v2.val,v3.val]) r833 i3 before.2.2
    have z4 : Free (@F.builtin_get_own_prop_default_0).val := assembled (k:="builtin_get_own_prop_default") (xs:=[]) r132 trivial
    have z5 : Free (@F.spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_default_0) v2 v3).val := assembled (k:="spec_object_get_own_prop_1") (xs:=[(@F.builtin_get_own_prop_default_0).val,v2.val,v3.val]) r833 ⟨z4, z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_object_get_own_prop_1_3 (F.builtin_get_own_prop_default_0) v2 v3) v5) := ⟨⟨i1, i2, (@total_spec_object_get_own_prop_1_3 (@F.builtin_get_own_prop_default_0) v2 v3 (@total_builtin_get_own_prop_default_0).2 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_string_0).val,v2.val,v3.val] i3))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z8 : Free v5.val := (firstChild prior h1).2
    have z9 : Free (@F.spec_string_get_own_prop_1_3 v2 v3 v5).val := assembled (k:="spec_string_get_own_prop_1") (xs:=[v2.val,v3.val,v5.val]) r857 ⟨z3.2.1, z3.2.2.1, z8, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_string_get_own_prop_1_3 v2 v3 v5) v4) := ⟨⟨i1, i2, (@total_spec_string_get_own_prop_1_3 v2 v3 v5 (Witness.total v2 rfl) (first (rest (rest (inputs "spec_object_get_own_prop_1" [(@F.builtin_get_own_prop_string_0).val,v2.val,v3.val] i3)))) d1).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z12 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z12⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 entry before _prior => by
    have i3 : (@F.spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] := projected (k:="spec_string_get_own_prop_1") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val]) r857 i3 before.2.2
    exact ⟨⟨(first (rest (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_some_1 v5)).val] i3)))), z3.2.2.1⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_string_get_own_prop_1_3 v3 v4 (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] := projected (k:="spec_string_get_own_prop_1") (xs:=[v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val]) r857 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.full_descriptor_undef_0).val] := @expose_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) (first (rest (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))) z3.2.2.1
    have z5 : Free (@F.prim_string_1 v4).val := bounded_prim (@F.prim_string_1 v4) (@total_prim_string_1 v4 (first (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))).2
    have z6 : Free (@F.value_prim_1 (@F.prim_string_1 v4)).val := @make_value_prim_1 (@F.prim_string_1 v4) z5
    have z7 : Free (@F.spec_to_int32_1 (@F.value_prim_1 (@F.prim_string_1 v4))).val := assembled (k:="spec_to_int32") (xs:=[(@F.value_prim_1 (@F.prim_string_1 v4)).val]) r886 ⟨z6, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_to_int32_1 v4) v5) := ⟨⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))))), i2, (@total_spec_to_int32_1 (@F.value_prim_1 (@F.prim_string_1 v4)) (@total_value_prim_1 (@F.prim_string_1 v4) (@total_prim_string_1 v4 (first (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))).2).2).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v5.val.ok = true := (firstChild prior h1).1
    have z10 : Free v5.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_string_get_own_prop_2_3 v3 v4 v5).val := assembled (k:="spec_string_get_own_prop_2") (xs:=[v3.val,v4.val,v5.val]) r858 ⟨z3.1, z3.2.1, z10, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_string_get_own_prop_2_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,(@F.full_descriptor_undef_0).val] (first (rest (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3)))))), i2, (@total_spec_string_get_own_prop_2_3 v3 v4 v5 (Witness.total v3 rfl) (first (rest (inputs "spec_string_get_own_prop_1" [v3.val,v4.val,(@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val] i3))) d1).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v6.val.ok = true := (later prior h2).1
    have z14 : Free v6.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_string_get_own_prop_2_3 v3 v4 (@F.ret_2 .t_int v1 v5)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] := projected (k:="spec_string_get_own_prop_2") (xs:=[v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val]) r858 i3 before.2.2
    have z4 : FreeList [v1.val,v5.val] := @expose_ret_2 .t_int v1 v5 (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))) z3.2.2.1
    have z5 : Free (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.abs_1 v5))).val := bounded_prim (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.abs_1 v5))) (SiteModel.Rep.clean (primNumber (@F.JsNumber_of_int_1 (@F.abs_1 v5)) (numberOfInt (@F.abs_1 v5) (Stored.integerFits (@F.abs_1 v5) (by obtain ⟨w_0_0, w_0_1⟩ := shapeInt v5 (Stored.integerFits v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))))); exact (@total_abs_1 v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))))))) w_0_0 w_0_1).2)))))
    have z6 : Free (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.abs_1 v5)))).val := @make_value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.abs_1 v5))) z5
    have z7 : Free (@F.spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.abs_1 v5))))).val := assembled (k:="spec_to_string") (xs:=[(@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.abs_1 v5)))).val]) r898 ⟨z6, trivial⟩
    have h1 : Ready (.expr v1 v2 (F.spec_to_string_1 (F.abs_1 v5)) v6) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))), i2, (@total_spec_to_string_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.abs_1 v5)))) (SiteModel.Rep.clean (primValue (@F.prim_number_1 (@F.JsNumber_of_int_1 (@F.abs_1 v5))) (primNumber (@F.JsNumber_of_int_1 (@F.abs_1 v5)) (numberOfInt (@F.abs_1 v5) (Stored.integerFits (@F.abs_1 v5) (by obtain ⟨w_0_0, w_0_1⟩ := shapeInt v5 (Stored.integerFits v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))))); exact (@total_abs_1 v5 (first (rest (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))))))) w_0_0 w_0_1).2))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z10 : Free v6.val := (firstChild prior h1).2
    have z11 : Free (@F.spec_string_get_own_prop_3_3 v3 v4 v6).val := assembled (k:="spec_string_get_own_prop_3") (xs:=[v3.val,v4.val,v6.val]) r859 ⟨z3.1, z3.2.1, z10, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_string_get_own_prop_3_3 v3 v4 v6) v7) := ⟨⟨(first (inputs "ret" [v1.val,v5.val] (first (rest (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3)))))), i2, (@total_spec_string_get_own_prop_3_3 v3 v4 v6 (Witness.total v3 rfl) (first (rest (inputs "spec_string_get_own_prop_2" [v3.val,v4.val,(@F.ret_2 .t_int v1 v5).val] i3))) d1).2⟩, ⟨z4.1, before.2.1, z11⟩⟩
    have d2 : v7.val.ok = true := (later prior h2).1
    have z14 : Free v7.val := (later prior h2).2
    exact ⟨⟨d2, z14⟩, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry before _prior => by
    have i3 : (@F.spec_string_get_own_prop_3_3 v3 v4 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] := projected (k:="spec_string_get_own_prop_3") (xs:=[v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r859 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (first (rest (rest (inputs "spec_string_get_own_prop_3" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))) z3.2.2.1
    have z9 : Free (@F.full_descriptor_undef_0).val := assembled (k:="full_descriptor_undef") (xs:=[]) r288 trivial
    have z10 : Free (@F.ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0)).val := @make_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) z4.1 z9
    exact ⟨⟨(@total_ret_2 .t_full_descriptor v1 (@F.full_descriptor_undef_0) (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] (first (rest (rest (inputs "spec_string_get_own_prop_3" [v3.val,v4.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))))) (@total_full_descriptor_undef_0).2).2, z10⟩, noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_string_get_own_prop_3_3 v3 v5 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))))).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] := projected (k:="spec_string_get_own_prop_3") (xs:=[v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val]) r859 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) (first (rest (rest (inputs "spec_string_get_own_prop_3" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3)))) z3.2.2.1
    have z9 : Free (@F.value_prim_1 (@F.prim_string_1 v4)).val := objectValue v1 v3 (@F.value_prim_1 (@F.prim_string_1 v4)) g1 z4.1
    have z10 : FreeList [(@F.prim_string_1 v4).val] := @expose_value_prim_1 (@F.prim_string_1 v4) (first (rest (rest (inputs "object_prim_value" [v1.val,v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (positive g1))))) z9
    have z11 : FreeList [v4.val] := @expose_prim_string_1 v4 (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (rest (rest (inputs "object_prim_value" [v1.val,v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (positive g1))))))) z10.1
    have z12 : Free (@F.spec_string_get_own_prop_4_2 v5 v4).val := assembled (k:="spec_string_get_own_prop_4") (xs:=[v5.val,v4.val]) r860 ⟨z3.2.1, z11.1, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_string_get_own_prop_4_2 v5 v4) v6) := ⟨⟨(first (inputs "object_prim_value" [v1.val,v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (positive g1))), i2, (@total_spec_string_get_own_prop_4_2 v5 v4 (first (rest (inputs "spec_string_get_own_prop_3" [v3.val,v5.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5))))).val] i3))) (first (inputs "prim_string" [v4.val] (first (inputs "value_prim" [(@F.prim_string_1 v4).val] (first (rest (rest (inputs "object_prim_value" [v1.val,v3.val,(@F.value_prim_1 (@F.prim_string_1 v4)).val] (positive g1)))))))))).2⟩, ⟨z4.1, before.2.1, z12⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z15 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z15⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_string_get_own_prop_4_2 v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val,v3.val] := projected (k:="spec_string_get_own_prop_4") (xs:=[v2.val,v3.val]) r860 i3 before.2.2
    have z4 : Free (@F.prim_string_1 v2).val := bounded_prim (@F.prim_string_1 v2) (@total_prim_string_1 v2 (first (inputs "spec_string_get_own_prop_4" [v2.val,v3.val] i3))).2
    have z5 : Free (@F.value_prim_1 (@F.prim_string_1 v2)).val := @make_value_prim_1 (@F.prim_string_1 v2) z4
    have z6 : Free (@F.spec_to_int32_1 (@F.value_prim_1 (@F.prim_string_1 v2))).val := assembled (k:="spec_to_int32") (xs:=[(@F.value_prim_1 (@F.prim_string_1 v2)).val]) r886 ⟨z5, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_to_int32_1 v2) v4) := ⟨⟨i1, i2, (@total_spec_to_int32_1 (@F.value_prim_1 (@F.prim_string_1 v2)) (@total_value_prim_1 (@F.prim_string_1 v2) (@total_prim_string_1 v2 (first (inputs "spec_string_get_own_prop_4" [v2.val,v3.val] i3))).2).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    have z10 : Free (@F.spec_string_get_own_prop_5_2 v3 v4).val := assembled (k:="spec_string_get_own_prop_5") (xs:=[v3.val,v4.val]) r861 ⟨z3.2.1, z9, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_string_get_own_prop_5_2 v3 v4) v5) := ⟨⟨i1, i2, (@total_spec_string_get_own_prop_5_2 v3 v4 (first (rest (inputs "spec_string_get_own_prop_4" [v2.val,v3.val] i3))) d1).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v5.val.ok = true := (later prior h2).1
    have z13 : Free v5.val := (later prior h2).2
    exact ⟨⟨d2, z13⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 g1 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_string_get_own_prop_5_2 v3 (@F.ret_2 .t_int v1 v4)).val.ok = true := entry.2.2
    have z3 : FreeList [v3.val,(@F.ret_2 .t_int v1 v4).val] := projected (k:="spec_string_get_own_prop_5") (xs:=[v3.val,(@F.ret_2 .t_int v1 v4).val]) r861 i3 before.2.2
    have z4 : FreeList [v1.val,v4.val] := @expose_ret_2 .t_int v1 v4 (first (rest (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))) z3.2.1
    have z5 : Free (@F.String_length_1 v3).val := bounded_int (@F.String_length_1 v3) (SiteModel.Rep.clean (sizeRep v3 (Stored.stringFits v3 (first (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3)))))
    have z6 : Free v5.val := moved g1 z5
    have z7 : Free (@F.spec_string_get_own_prop_6_3 v3 v4 v5).val := assembled (k:="spec_string_get_own_prop_6") (xs:=[v3.val,v4.val,v5.val]) r862 ⟨z3.1, z4.2.1, z6, trivial⟩
    have h2 : Ready (.spec v1 v2 (F.spec_string_get_own_prop_6_3 v3 v4 v5) v6) := ⟨⟨(first (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))), i2, (@total_spec_string_get_own_prop_6_3 v3 v4 v5 (first (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3)) (first (rest (inputs "ret" [v1.val,v4.val] (first (rest (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3)))))) (transfer g1 (SiteModel.Rep.clean (sizeRep v3 (Stored.stringFits v3 (first (inputs "spec_string_get_own_prop_5" [v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))))).2⟩, ⟨z4.1, before.2.1, z7⟩⟩
    have d2 : v6.val.ok = true := (firstChild prior h2).1
    have z10 : Free v6.val := (firstChild prior h2).2
    exact ⟨⟨d2, z10⟩, oneMore h2⟩)
  (fun v0 _v1 _v2 _v3 _v4 _g1 _gextra1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have z4 : Free (@F.full_descriptor_undef_0).val := assembled (k:="full_descriptor_undef") (xs:=[]) r288 trivial
    have z5 : Free (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0)).val := @make_ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0) before.1 z4
    exact ⟨⟨(@total_ret_2 .t_full_descriptor v0 (@F.full_descriptor_undef_0) i1 (@total_full_descriptor_undef_0).2).2, z5⟩, noMore⟩)
  (fun v0 _v1 v2 v3 v4 g1 _gextra1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_string_get_own_prop_6_3 v2 v3 v4).val.ok = true := entry.2.2
    have z4 : Free (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45))).val := bounded_prim (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45))) (@total_prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)) (by obtain ⟨w_0_0, w_0_1⟩ := shapeString v2 (Stored.stringFits v2 (first (inputs "spec_string_get_own_prop_6" [v2.val,v3.val,v4.val] i3))); obtain ⟨w_1_0, w_1_1⟩ := shapeInt v3 (Stored.integerFits v3 (first (rest (inputs ">" [v4.val,v3.val] (positive g1))))); obtain ⟨w_2_0, w_2_1⟩ := shapeInt (@F.sym45) (oneRep); exact (@total_string_sub_3 v2 v3 (@F.sym45) (first (inputs "spec_string_get_own_prop_6" [v2.val,v3.val,v4.val] i3)) (first (rest (inputs ">" [v4.val,v3.val] (positive g1)))) (@total_sym45).2 w_0_0 w_0_1 w_1_0 w_1_1 w_2_0 w_2_1).2)).2
    have z5 : Free (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))).val := @make_value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45))) z4
    have z6 : Free (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0)).val := @make_attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0) (SiteModel.Rep.clean (dataIntro (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0) (primValue (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45))) (primText (@F.string_sub_3 v2 v3 (@F.sym45)) (Stored.stringFits (@F.string_sub_3 v2 v3 (@F.sym45)) (by obtain ⟨w_0_0, w_0_1⟩ := shapeString v2 (Stored.stringFits v2 (first (inputs "spec_string_get_own_prop_6" [v2.val,v3.val,v4.val] i3))); obtain ⟨w_1_0, w_1_1⟩ := shapeInt v3 (Stored.integerFits v3 (first (rest (inputs ">" [v4.val,v3.val] (positive g1))))); obtain ⟨w_2_0, w_2_1⟩ := shapeInt (@F.sym45) (oneRep); exact (@total_string_sub_3 v2 v3 (@F.sym45) (first (inputs "spec_string_get_own_prop_6" [v2.val,v3.val,v4.val] i3)) (first (rest (inputs ">" [v4.val,v3.val] (positive g1)))) (@total_sym45).2 w_0_0 w_0_1 w_1_0 w_1_1 w_2_0 w_2_1).2)))) (@total_false_0).2 (@total_true_0).2 (@total_false_0).2)) z5
    have z7 : Free (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0))).val := @make_attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0)) z6
    have z8 : Free (@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0)))).val := @make_full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0))) z7
    have z9 : Free (@F.ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0))))).val := @make_ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0)))) before.1 z8
    exact ⟨⟨(@total_ret_2 .t_full_descriptor v0 (@F.full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0)))) i1 (@total_full_descriptor_some_1 (@F.attributes_data_of_1 (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0))) (SiteModel.Rep.clean (dataField (@F.attributes_data_intro_4 (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0)) (dataIntro (@F.value_prim_1 (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45)))) (@F.false_0) (@F.true_0) (@F.false_0) (primValue (@F.prim_string_1 (@F.string_sub_3 v2 v3 (@F.sym45))) (primText (@F.string_sub_3 v2 v3 (@F.sym45)) (Stored.stringFits (@F.string_sub_3 v2 v3 (@F.sym45)) (by obtain ⟨w_0_0, w_0_1⟩ := shapeString v2 (Stored.stringFits v2 (first (inputs "spec_string_get_own_prop_6" [v2.val,v3.val,v4.val] i3))); obtain ⟨w_1_0, w_1_1⟩ := shapeInt v3 (Stored.integerFits v3 (first (rest (inputs ">" [v4.val,v3.val] (positive g1))))); obtain ⟨w_2_0, w_2_1⟩ := shapeInt (@F.sym45) (oneRep); exact (@total_string_sub_3 v2 v3 (@F.sym45) (first (inputs "spec_string_get_own_prop_6" [v2.val,v3.val,v4.val] i3)) (first (rest (inputs ">" [v4.val,v3.val] (positive g1)))) (@total_sym45).2 w_0_0 w_0_1 w_1_0 w_1_1 w_2_0 w_2_1).2)))) (@total_false_0).2 (@total_true_0).2 (@total_false_0).2)))).2).2, z9⟩, noMore⟩)
  (fun v0 _v1 v2 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_get_value_1 (@F.resvalue_value_1 v2)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.resvalue_value_1 v2).val] := projected (k:="spec_get_value") (xs:=[(@F.resvalue_value_1 v2).val]) r762 i3 before.2.2
    have z4 : FreeList [v2.val] := @expose_resvalue_value_1 v2 (first (inputs "spec_get_value" [(@F.resvalue_value_1 v2).val] i3)) z3.1
    have z5 : Free (@F.ret_2 .t_value v0 v2).val := @make_ret_2 .t_value v0 v2 before.1 z4.1
    exact ⟨⟨(@total_ret_2 .t_value v0 v2 i1 (first (inputs "resvalue_value" [v2.val] (first (inputs "spec_get_value" [(@F.resvalue_value_1 v2).val] i3))))).2, z5⟩, noMore⟩)
  (fun v0 v1 _v2 v3 _g1 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have z5 : Free (@F.native_error_ref_0).val := bounded_native_error (@F.native_error_ref_0) (@total_native_error_ref_0).2
    have z6 : Free (@F.spec_error_spec_1 .t_value (@F.native_error_ref_0)).val := assembled (k:="spec_error_spec") (xs:=[(@F.native_error_ref_0).val]) r722 ⟨z5, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_error_spec_1 (F.native_error_ref_0)) v3) := ⟨⟨i1, i2, (@total_spec_error_spec_1 .t_value (@F.native_error_ref_0) (@total_native_error_ref_0).2).2⟩, ⟨before.1, before.2.1, z6⟩⟩
    have d2 : v3.val.ok = true := (firstChild prior h2).1
    have z9 : Free v3.val := (firstChild prior h2).2
    exact ⟨⟨d2, z9⟩, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 g2 _g3 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_get_value_1 (@F.resvalue_ref_1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.resvalue_ref_1 v3).val] := projected (k:="spec_get_value") (xs:=[(@F.resvalue_ref_1 v3).val]) r762 i3 before.2.2
    have z4 : FreeList [v3.val] := @expose_resvalue_ref_1 v3 (first (inputs "spec_get_value" [(@F.resvalue_ref_1 v3).val] i3)) z3.1
    have z5 : Free (@F.ref_base_1 v3).val := @make_ref_base_1 v3 z4.1
    have z6 : Free (@F.ref_base_type_value_1 v0).val := moved g2.symm z5
    have z7 : FreeList [v0.val] := projected (k:="ref_base_type_value") (xs:=[v0.val]) r455 (transfer g2.symm (by exact (@total_ref_base_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)) z6
    have z8 : Free (@F.ref_name_1 v3).val := bounded_string (@F.ref_name_1 v3) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)
    have z9 : Free (@F.spec_prim_value_get_2 v0 (@F.ref_name_1 v3)).val := assembled (k:="spec_prim_value_get") (xs:=[v0.val,(@F.ref_name_1 v3).val]) r851 ⟨z7.1, z8, trivial⟩
    have h4 : Ready (.expr v1 v2 (F.spec_prim_value_get_2 v0 (F.ref_name_1 v3)) v4) := ⟨⟨i1, i2, (@total_spec_prim_value_get_2 v0 (@F.ref_name_1 v3) (first (inputs "ref_base_type_value" [v0.val] (transfer g2.symm (by exact (@total_ref_base_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)))) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)).2⟩, ⟨before.1, before.2.1, z9⟩⟩
    have d4 : v4.val.ok = true := (firstChild prior h4).1
    have z12 : Free v4.val := (firstChild prior h4).2
    have z13 : Free (@F.spec_get_value_ref_b_1_1 v4).val := assembled (k:="spec_get_value_ref_b_1") (xs:=[v4.val]) r763 ⟨z12, trivial⟩
    have h5 : Ready (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5) := ⟨⟨i1, i2, (@total_spec_get_value_ref_b_1_1 v4 d4).2⟩, ⟨before.1, before.2.1, z13⟩⟩
    have d5 : v5.val.ok = true := (later prior h5).1
    have z16 : Free v5.val := (later prior h5).2
    exact ⟨⟨d5, z16⟩, twoMore h4 h5⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 _g2 _g3 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have z5 : Free v0.val := bounded_object_loc v0 (Witness.total v0 rfl)
    have z9 : Free (@F.ref_name_1 v3).val := bounded_string (@F.ref_name_1 v3) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)
    have z10 : Free (@F.spec_object_get_2 v0 (@F.ref_name_1 v3)).val := assembled (k:="spec_object_get") (xs:=[v0.val,(@F.ref_name_1 v3).val]) r828 ⟨z5, z9, trivial⟩
    have h4 : Ready (.expr v1 v2 (F.spec_object_get_2 v0 (F.ref_name_1 v3)) v4) := ⟨⟨i1, i2, (@total_spec_object_get_2 v0 (@F.ref_name_1 v3) (Witness.total v0 rfl) (by exact (@total_ref_name_1 v3 (first (inputs "ref_is_property" [v3.val] (positive g1))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_is_property" [v3.val] (positive g1))))]; decide)).2)).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d4 : v4.val.ok = true := (firstChild prior h4).1
    have z13 : Free v4.val := (firstChild prior h4).2
    have z14 : Free (@F.spec_get_value_ref_b_1_1 v4).val := assembled (k:="spec_get_value_ref_b_1") (xs:=[v4.val]) r763 ⟨z13, trivial⟩
    have h5 : Ready (.spec v1 v2 (F.spec_get_value_ref_b_1_1 v4) v5) := ⟨⟨i1, i2, (@total_spec_get_value_ref_b_1_1 v4 d4).2⟩, ⟨before.1, before.2.1, z14⟩⟩
    have d5 : v5.val.ok = true := (later prior h5).1
    have z17 : Free v5.val := (later prior h5).2
    exact ⟨⟨d5, z17⟩, twoMore h4 h5⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.spec_get_value_ref_b_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] := projected (k:="spec_get_value_ref_b_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val]) r763 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "spec_get_value_ref_b_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 v3).val] := @expose_res_normal_1 (@F.resvalue_value_1 v3) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_b_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))) z4.2.1
    have z6 : FreeList [v3.val] := @expose_resvalue_value_1 v3 (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_b_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))))) z5.1
    have z7 : Free (@F.ret_2 .t_value v1 v3).val := @make_ret_2 .t_value v1 v3 z4.1 z6.1
    exact ⟨⟨(@total_ret_2 .t_value v1 v3 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_b_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))) (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_b_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))))))))).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 g1 entry before prior => by
    have i1 : v1.val.ok = true := entry.1
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_get_value_1 (@F.resvalue_ref_1 v3)).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.resvalue_ref_1 v3).val] := projected (k:="spec_get_value") (xs:=[(@F.resvalue_ref_1 v3).val]) r762 i3 before.2.2
    have z4 : FreeList [v3.val] := @expose_resvalue_ref_1 v3 (first (inputs "spec_get_value" [(@F.resvalue_ref_1 v3).val] i3)) z3.1
    have z5 : Free (@F.ref_base_1 v3).val := @make_ref_base_1 v3 z4.1
    have z6 : Free (@F.ref_base_type_env_loc_1 v0).val := moved g1.symm z5
    have z7 : FreeList [v0.val] := projected (k:="ref_base_type_env_loc") (xs:=[v0.val]) r454 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2 z6
    have z8 : Free (@F.ref_name_1 v3).val := bounded_string (@F.ref_name_1 v3) (by exact (@total_ref_name_1 v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))))]; decide)).2)
    have z9 : Free (@F.ref_strict_1 v3).val := bounded_bool (@F.ref_strict_1 v3) (by exact (@total_ref_strict_1 v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))))]; decide)).2)
    have z10 : Free (@F.spec_env_record_get_binding_value_3 v0 (@F.ref_name_1 v3) (@F.ref_strict_1 v3)).val := assembled (k:="spec_env_record_get_binding_value") (xs:=[v0.val,(@F.ref_name_1 v3).val,(@F.ref_strict_1 v3).val]) r703 ⟨z7.1, z8, z9, trivial⟩
    have h2 : Ready (.expr v1 v2 (F.spec_env_record_get_binding_value_3 v0 (F.ref_name_1 v3) (F.ref_strict_1 v3)) v4) := ⟨⟨i1, i2, (@total_spec_env_record_get_binding_value_3 v0 (@F.ref_name_1 v3) (@F.ref_strict_1 v3) (Witness.total v0 rfl) (by exact (@total_ref_name_1 v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))))]; decide)).2) (by exact (@total_ref_strict_1 v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))) (by rw [widthRef v3 (Stored.refFits v3 (first (inputs "ref_base" [v3.val] (transfer g1 (@total_ref_base_type_env_loc_1 v0 (Witness.total v0 rfl)).2))))]; decide)).2)).2⟩, ⟨before.1, before.2.1, z10⟩⟩
    have d2 : v4.val.ok = true := (firstChild prior h2).1
    have z13 : Free v4.val := (firstChild prior h2).2
    have z14 : Free (@F.spec_get_value_ref_c_1_1 v4).val := assembled (k:="spec_get_value_ref_c_1") (xs:=[v4.val]) r764 ⟨z13, trivial⟩
    have h3 : Ready (.spec v1 v2 (F.spec_get_value_ref_c_1_1 v4) v5) := ⟨⟨i1, i2, (@total_spec_get_value_ref_c_1_1 v4 d2).2⟩, ⟨before.1, before.2.1, z14⟩⟩
    have d3 : v5.val.ok = true := (later prior h3).1
    have z17 : Free v5.val := (later prior h3).2
    exact ⟨⟨d3, z17⟩, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 entry before _prior => by
    have i3 : (@F.spec_get_value_ref_c_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] := projected (k:="spec_get_value_ref_c_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val]) r764 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] := @expose_out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (first (inputs "spec_get_value_ref_c_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)) z3.1
    have z5 : FreeList [(@F.resvalue_value_1 v3).val] := @expose_res_normal_1 (@F.resvalue_value_1 v3) (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_c_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))) z4.2.1
    have z6 : FreeList [v3.val] := @expose_resvalue_value_1 v3 (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_c_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))))))) z5.1
    have z7 : Free (@F.ret_2 .t_value v1 v3).val := @make_ret_2 .t_value v1 v3 z4.1 z6.1
    exact ⟨⟨(@total_ret_2 .t_value v1 v3 (first (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_c_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))) (first (inputs "resvalue_value" [v3.val] (first (inputs "res_normal" [(@F.resvalue_value_1 v3).val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 (@F.resvalue_value_1 v3)).val] (first (inputs "spec_get_value_ref_c_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))))))))).2, z7⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_expr_get_value_1 v2).val.ok = true := entry.2.2
    have z3 : FreeList [v2.val] := projected (k:="spec_expr_get_value") (xs:=[v2.val]) r724 i3 before.2.2
    have h1 : Ready (.expr v0 v1 v2 v3) := ⟨⟨i1, i2, (first (inputs "spec_expr_get_value" [v2.val] i3))⟩, ⟨before.1, before.2.1, z3.1⟩⟩
    have d1 : v3.val.ok = true := (firstChild prior h1).1
    have z6 : Free v3.val := (firstChild prior h1).2
    have z7 : Free (@F.spec_expr_get_value_1_1 v3).val := assembled (k:="spec_expr_get_value_1") (xs:=[v3.val]) r725 ⟨z6, trivial⟩
    have h2 : Ready (.spec v0 v1 (F.spec_expr_get_value_1_1 v3) v4) := ⟨⟨i1, i2, (@total_spec_expr_get_value_1_1 v3 d1).2⟩, ⟨before.1, before.2.1, z7⟩⟩
    have d2 : v4.val.ok = true := (later prior h2).1
    have z10 : Free v4.val := (later prior h2).2
    exact ⟨⟨d2, z10⟩, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 entry before prior => by
    have i2 : v2.val.ok = true := entry.2.1
    have i3 : (@F.spec_expr_get_value_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] := projected (k:="spec_expr_get_value_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r725 i3 before.2.2
    have z4 : FreeList [v1.val,(@F.res_normal_1 v3).val] := @expose_out_ter_2 v1 (@F.res_normal_1 v3) (first (inputs "spec_expr_get_value_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)) z3.1
    have z5 : FreeList [v3.val] := @expose_res_normal_1 v3 (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "spec_expr_get_value_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))))) z4.2.1
    have z6 : Free (@F.spec_get_value_1 v3).val := assembled (k:="spec_get_value") (xs:=[v3.val]) r762 ⟨z5.1, trivial⟩
    have h1 : Ready (.spec v1 v2 (F.spec_get_value_1 v3) v4) := ⟨⟨(first (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "spec_expr_get_value_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))), i2, (@total_spec_get_value_1 v3 (first (inputs "res_normal" [v3.val] (first (rest (inputs "out_ter" [v1.val,(@F.res_normal_1 v3).val] (first (inputs "spec_expr_get_value_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))))))).2⟩, ⟨z4.1, before.2.1, z6⟩⟩
    have d1 : v4.val.ok = true := (firstChild prior h1).1
    have z9 : Free v4.val := (firstChild prior h1).2
    exact ⟨⟨d1, z9⟩, oneMore h1⟩)
  (fun v0 _v1 v2 v3 v4 g1 entry before _prior => by
    have i1 : v0.val.ok = true := entry.1
    have i3 : (@F.spec_lexical_env_get_identifier_ref_3 (@F.nil_0 .t_env_loc) v2 v3).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.nil_0 .t_env_loc).val,v2.val,v3.val] := projected (k:="spec_lexical_env_get_identifier_ref") (xs:=[(@F.nil_0 .t_env_loc).val,v2.val,v3.val]) r766 i3 before.2.2
    have z4 : Free (@F.undef_0).val := bounded_prim (@F.undef_0) (@total_undef_0).2
    have z5 : Free (@F.value_prim_1 (@F.undef_0)).val := @make_value_prim_1 (@F.undef_0) z4
    have z6 : Free (@F.ref_create_value_3 (@F.value_prim_1 (@F.undef_0)) v2 v3).val := @make_ref_create_value_3 (@F.value_prim_1 (@F.undef_0)) v2 v3 z5 z3.2.1 z3.2.2.1
    have z7 : Free v4.val := moved g1 z6
    have z8 : Free (@F.ret_2 .t_ref v0 v4).val := @make_ret_2 .t_ref v0 v4 before.1 z7
    exact ⟨⟨(@total_ret_2 .t_ref v0 v4 i1 (transfer g1 (@total_ref_create_value_3 (@F.value_prim_1 (@F.undef_0)) v2 v3 (@total_value_prim_1 (@F.undef_0) (@total_undef_0).2).2 (first (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.nil_0 .t_env_loc).val,v2.val,v3.val] i3))) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.nil_0 .t_env_loc).val,v2.val,v3.val] i3))))).2)).2, z8⟩, noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 entry before prior => by
    have i1 : v0.val.ok = true := entry.1
    have i2 : v1.val.ok = true := entry.2.1
    have i3 : (@F.spec_lexical_env_get_identifier_ref_3 (@F.sym47 .t_env_loc v2 v3) v4 v5).val.ok = true := entry.2.2
    have z3 : FreeList [(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val] := projected (k:="spec_lexical_env_get_identifier_ref") (xs:=[(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val]) r766 i3 before.2.2
    have z4 : FreeList [v2.val,v3.val] := @expose_sym47 .t_env_loc v2 v3 rfl (first (inputs "spec_lexical_env_get_identifier_ref" [(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val] i3)) z3.1
    have z5 : Free (@F.spec_lexical_env_get_identifier_ref_1_4 v2 v3 v4 v5).val := assembled (k:="spec_lexical_env_get_identifier_ref_1") (xs:=[v2.val,v3.val,v4.val,v5.val]) r767 ⟨z4.1, z4.2.1, z3.2.1, z3.2.2.1, trivial⟩
    have h1 : Ready (.spec v0 v1 (F.spec_lexical_env_get_identifier_ref_1_4 v2 v3 v4 v5) v6) := ⟨⟨i1, i2, (@total_spec_lexical_env_get_identifier_ref_1_4 v2 v3 v4 v5 (Witness.total v2 rfl) (first (rest (inputs "::" [v2.val,v3.val] (first (inputs "spec_lexical_env_get_identifier_ref" [(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val] i3))))) (first (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val] i3))) (first (rest (rest (inputs "spec_lexical_env_get_identifier_ref" [(@F.sym47 .t_env_loc v2 v3).val,v4.val,v5.val] i3))))).2⟩, ⟨before.1, before.2.1, z5⟩⟩
    have d1 : v6.val.ok = true := (firstChild prior h1).1
    have z8 : Free v6.val := (firstChild prior h1).2
    exact ⟨⟨d1, z8⟩, oneMore h1⟩)
  step

end JsProof.JSCert.Typed.NoSymbols
