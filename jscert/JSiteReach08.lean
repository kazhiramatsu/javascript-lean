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

theorem transferFamily08 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family08 cfg g xs) : Transfer base g xs :=
  Execution.Family08.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 v2 v3 v4 _v5 _v6 v7 v8 v9 v10 v11 _g1 _g2 _g3 entry _result origin prior => by
    have i3 : (@F.expr_prepost_3_3 v4 (@F.res_normal_1 v3) (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8)))) (Site.first (Site.rest (Site.rest (Site.inputs "expr_prepost_3" [v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val] i3))))).mp (availableSlot ((readNode (k:="expr_prepost_3") (xs:=[v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val]) r272 marker272 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_prepost_3" [v4.val,(@F.res_normal_1 v3).val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v8))))).val] i3)))))
    have p4 : Post base (.expr v1 v2 (F.spec_put_value_2 v3 v9) v10) := firstChild prior
    have h4 : Entry base (.expr v1 v2 (F.spec_put_value_2 v3 v9) v10) := ⟨z3, (.inl (neutral (k:="spec_put_value") (xs:=[v3.val,(@F.value_prim_1 (@F.prim_number_1 v9)).val]) r855 marker855))⟩
    have d4 : Return base (.expr v1 v2 (F.spec_put_value_2 v3 v9) v10) := p4.2.2 h4
    have p5 : Post base (.expr v1 v2 (F.expr_prepost_4_2 v7 v10) v11) := later prior
    have h5 : Entry base (.expr v1 v2 (F.expr_prepost_4_2 v7 v10) v11) := ⟨z3, (.inl ((node (k:="expr_prepost_4") (xs:=[v7.val,v10.val]) r273 marker273 p5.1.2.2).mpr ⟨fun _ => d4, trivial⟩))⟩
    have d5 : Return base (.expr v1 v2 (F.expr_prepost_4_2 v7 v10) v11) := p5.2.2 h5
    exact ⟨d5, twoMore h4 h5⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.expr_prepost_4_2 v3 (@F.out_void_1 v1)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outVoid v1 (Site.first (Site.rest (Site.inputs "expr_prepost_4" [v3.val,(@F.out_void_1 v1).val] i3)))).mp (availableSlot ((readNode (k:="expr_prepost_4") (xs:=[v3.val,(@F.out_void_1 v1).val]) r273 marker273 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_prepost_4" [v3.val,(@F.out_void_1 v1).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v3) v4) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v3) v4) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v3.val]) r724 marker724))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v3) v4) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.expr_unary_op_1_2 v2 v4) v5) := later prior
    have h3 : Entry base (.expr v0 v1 (F.expr_unary_op_1_2 v2 v4) v5) := ⟨origin.1, (.inl ((node (k:="expr_unary_op_1") (xs:=[v2.val,v4.val]) r281 marker281 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.expr_unary_op_1_2 v2 v4) v5) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.expr_unary_op_1_2 v3 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "expr_unary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3)))).mp (availableSlot ((readNode (k:="expr_unary_op_1") (xs:=[v3.val,(@F.ret_2 .t_value v1 v4).val]) r281 marker281 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_unary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.expr_unary_op_2_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.expr_unary_op_2_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="expr_unary_op_2") (xs:=[v3.val,v4.val]) r282 marker282))⟩
    have d1 : Return base (.expr v1 v2 (F.expr_unary_op_2_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 v2 v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 v2 v3) := ⟨origin.1, (.inl (expression v2 p1.1.2.2))⟩
    have d1 : Return base (.expr v0 v1 v2 v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_delete_1_1 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_delete_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="expr_delete_1") (xs:=[v3.val]) r241 marker241 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_delete_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 _g1 entry result origin _prior => by
    have i3 : (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 v3))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 v3) (Site.first (Site.inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3))).mp (availableSlot ((readNode (k:="expr_delete_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val]) r241 marker241 i3) origin.2).1 (Site.first (Site.inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 v3)).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 _g1 entry _result origin prior => by
    have i3 : (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)) (Site.first (Site.inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3))).mp (availableSlot ((readNode (k:="expr_delete_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val]) r241 marker241 i3) origin.2).1 (Site.first (Site.inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3)))
    have p2 : Post base (.expr v1 v2 (F.expr_delete_2_1 v3) v4) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.expr_delete_2_1 v3) v4) := ⟨z3, (.inl (neutral (k:="expr_delete_2") (xs:=[v3.val]) r242 marker242))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_delete_2_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 v3 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_syntax_0)) v3) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_syntax_0)) v3) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_syntax_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_syntax_0)) v3) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _g1 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.true_0))))) result).mpr origin.1), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 _g2 entry _result origin prior => by
    have i3 : (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)) (Site.first (Site.inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3))).mp (availableSlot ((readNode (k:="expr_delete_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val]) r241 marker241 i3) origin.2).1 (Site.first (Site.inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3)))
    have p3 : Post base (.expr v1 v2 (F.spec_to_object_1 v4) v5) := firstChild prior
    have h3 : Entry base (.expr v1 v2 (F.spec_to_object_1 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_to_object") (xs:=[v4.val]) r894 marker894))⟩
    have d3 : Return base (.expr v1 v2 (F.spec_to_object_1 v4) v5) := p3.2.2 h3
    have p4 : Post base (.expr v1 v2 (F.expr_delete_3_2 v3 v5) v6) := later prior
    have h4 : Entry base (.expr v1 v2 (F.expr_delete_3_2 v3 v5) v6) := ⟨z3, (.inl ((node (k:="expr_delete_3") (xs:=[v3.val,v5.val]) r243 marker243 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v1 v2 (F.expr_delete_3_2 v3 v5) v6) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.expr_delete_3_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4))) (Site.first (Site.rest (Site.inputs "expr_delete_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3)))).mp (availableSlot ((readNode (k:="expr_delete_3") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val]) r243 marker243 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_delete_3" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_object_1 v4)))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_delete_3 v4 (F.ref_name_1 v3) (F.ref_strict_1 v3)) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_delete_3 v4 (F.ref_name_1 v3) (F.ref_strict_1 v3)) v5) := ⟨z3, (.inl (neutral (k:="spec_object_delete") (xs:=[v4.val,(@F.ref_name_1 v3).val,(@F.ref_strict_1 v3).val]) r825 marker825))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_delete_3 v4 (F.ref_name_1 v3) (F.ref_strict_1 v3)) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 v3 v4 v5 _g1 entry _result origin prior => by
    have i3 : (@F.expr_delete_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)) (Site.first (Site.inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3))).mp (availableSlot ((readNode (k:="expr_delete_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val]) r241 marker241 i3) origin.2).1 (Site.first (Site.inputs "expr_delete_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3)))
    have p2 : Post base (.expr v1 v2 (F.expr_delete_4_2 v3 v4) v5) := firstChild prior
    have h2 : Entry base (.expr v1 v2 (F.expr_delete_4_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="expr_delete_4") (xs:=[v3.val,v4.val]) r244 marker244))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_delete_4_2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_syntax_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_syntax_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_syntax_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_syntax_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_env_record_delete_binding_2 v3 (F.ref_name_1 v2)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_env_record_delete_binding_2 v3 (F.ref_name_1 v2)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_env_record_delete_binding") (xs:=[v3.val,(@F.ref_name_1 v2).val]) r701 marker701))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_env_record_delete_binding_2 v3 (F.ref_name_1 v2)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 _v1 _v2 _entry result origin _prior => by
    exact ⟨((Reach.outState v0 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.undef_0)))) result).mpr origin.1), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 v2 v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 v2 v3) := ⟨origin.1, (.inl (expression v2 p1.1.2.2))⟩
    have d1 : Return base (.expr v0 v1 v2 v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_typeof_1_1 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_typeof_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="expr_typeof_1") (xs:=[v3.val]) r278 marker278 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_typeof_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 entry _result origin prior => by
    have i3 : (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 v3)) (Site.first (Site.inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3))).mp (availableSlot ((readNode (k:="expr_typeof_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val]) r278 marker278 i3) origin.2).1 (Site.first (Site.inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 v3))).val] i3)))
    have p1 : Post base (.expr v1 v2 (F.expr_typeof_2_1 (F.ret_2 v1 v3)) v4) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.expr_typeof_2_1 (F.ret_2 v1 v3)) v4) := ⟨z3, (.inl ((node (k:="expr_typeof_2") (xs:=[(@F.ret_2 .t_value v1 v3).val]) r279 marker279 p1.1.2.2).mpr ⟨fun _ => ((Reach.returned v1 v3 (Site.first (Site.inputs "expr_typeof_2" [(@F.ret_2 .t_value v1 v3).val] p1.1.2.2))).mpr z3), trivial⟩))⟩
    have d1 : Return base (.expr v1 v2 (F.expr_typeof_2_1 (F.ret_2 v1 v3)) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun _v0 v1 v2 _v3 _g1 entry result origin _prior => by
    have i3 : (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2)) (Site.first (Site.inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2))).val] i3))).mp (availableSlot ((readNode (k:="expr_typeof_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2))).val]) r278 marker278 i3) origin.2).1 (Site.first (Site.inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v2))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 (@F.lit33))))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 _g1 entry _result origin prior => by
    have i3 : (@F.expr_typeof_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3)) (Site.first (Site.inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3))).mp (availableSlot ((readNode (k:="expr_typeof_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val]) r278 marker278 i3) origin.2).1 (Site.first (Site.inputs "expr_typeof_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_ref_1 v3))).val] i3)))
    have p2 : Post base (.spec v1 v2 (F.spec_get_value_1 v3) v4) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_get_value_1 v3) v4) := ⟨z3, (.inl (neutral (k:="spec_get_value") (xs:=[(@F.resvalue_ref_1 v3).val]) r762 marker762))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_get_value_1 v3) v4) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.expr_typeof_2_1 v4) v5) := later prior
    have h3 : Entry base (.expr v1 v2 (F.expr_typeof_2_1 v4) v5) := ⟨z3, (.inl ((node (k:="expr_typeof_2") (xs:=[v4.val]) r279 marker279 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.expr_typeof_2_1 v4) v5) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 _v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.expr_typeof_2_1 (@F.ret_2 .t_value v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.inputs "expr_typeof_2" [(@F.ret_2 .t_value v1 v4).val] i3))).mp (availableSlot ((readNode (k:="expr_typeof_2") (xs:=[(@F.ret_2 .t_value v1 v4).val]) r279 marker279 i3) origin.2).1 (Site.first (Site.inputs "expr_typeof_2" [(@F.ret_2 .t_value v1 v4).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v2)))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_number") (xs:=[v2.val]) r891 marker891))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_number") (xs:=[v2.val]) r891 marker891))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_number_1 v2) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_unary_op_neg_1_1 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_unary_op_neg_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="expr_unary_op_neg_1") (xs:=[v3.val]) r284 marker284 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_unary_op_neg_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.expr_unary_op_neg_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3)))) (Site.first (Site.inputs "expr_unary_op_neg_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3))).mp (availableSlot ((readNode (k:="expr_unary_op_neg_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val]) r284 marker284 i3) origin.2).1 (Site.first (Site.inputs "expr_unary_op_neg_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v3))))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 (@F.JsNumber_neg_1 v3))))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_to_int32_1 v2) v3) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_to_int32_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_int32") (xs:=[v2.val]) r886 marker886))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_to_int32_1 v2) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_unary_op_bitwise_not_1_1 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_unary_op_bitwise_not_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="expr_unary_op_bitwise_not_1") (xs:=[v3.val]) r283 marker283 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_unary_op_bitwise_not_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  step

theorem transferFamily09 {cfg : Input} {g : Judgment} {xs : List Judgment}
    (base : Watch) (step : Execution.Family09 cfg g xs) : Transfer base g xs :=
  Execution.Family09.rec (motive := fun g xs _ => Transfer base g xs)
  (fun _v0 v1 _v2 v3 v4 _g1 entry result origin _prior => by
    have i3 : (@F.expr_unary_op_bitwise_not_1_1 (@F.ret_2 .t_int v1 v3)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v3 (Site.first (Site.inputs "expr_unary_op_bitwise_not_1" [(@F.ret_2 .t_int v1 v3).val] i3))).mp (availableSlot ((readNode (k:="expr_unary_op_bitwise_not_1") (xs:=[(@F.ret_2 .t_int v1 v3).val]) r283 marker283 i3) origin.2).1 (Site.first (Site.inputs "expr_unary_op_bitwise_not_1" [(@F.ret_2 .t_int v1 v3).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_boolean_1 v2) v3) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_boolean_1 v2) v3) := ⟨origin.1, (.inl (neutral (k:="spec_to_boolean") (xs:=[v2.val]) r864 marker864))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_boolean_1 v2) v3) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_unary_op_not_1_1 v3) v4) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_unary_op_not_1_1 v3) v4) := ⟨origin.1, (.inl ((node (k:="expr_unary_op_not_1") (xs:=[v3.val]) r285 marker285 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_unary_op_not_1_1 v3) v4) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 entry result origin _prior => by
    have i3 : (@F.expr_unary_op_not_1_1 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3)))) (Site.first (Site.inputs "expr_unary_op_not_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3))).mp (availableSlot ((readNode (k:="expr_unary_op_not_1") (xs:=[(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val]) r285 marker285 i3) origin.2).1 (Site.first (Site.inputs "expr_unary_op_not_1" [(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 v3))))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_bool_1 (@F.neg_1 v3))))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_expr_get_value_1 v3) v5) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_expr_get_value_1 v3) v5) := ⟨origin.1, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v3.val]) r724 marker724))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_expr_get_value_1 v3) v5) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.expr_binary_op_1_3 v2 v5 v4) v6) := later prior
    have h3 : Entry base (.expr v0 v1 (F.expr_binary_op_1_3 v2 v5 v4) v6) := ⟨origin.1, (.inl ((node (k:="expr_binary_op_1") (xs:=[v2.val,v5.val,v4.val]) r223 marker223 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.expr_binary_op_1_3 v2 v5 v4) v6) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.expr_binary_op_1_3 v3 (@F.ret_2 .t_value v1 v4) v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "expr_binary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val] i3)))).mp (availableSlot ((readNode (k:="expr_binary_op_1") (xs:=[v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val]) r223 marker223 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_binary_op_1" [v3.val,(@F.ret_2 .t_value v1 v4).val,v5.val] i3))))
    have p1 : Post base (.spec v1 v2 (F.spec_expr_get_value_1 v5) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_expr_get_value_1 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_expr_get_value") (xs:=[v5.val]) r724 marker724))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_expr_get_value_1 v5) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_binary_op_2_3 v3 v4 v6) v7) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_binary_op_2_3 v3 v4 v6) v7) := ⟨z3, (.inl ((node (k:="expr_binary_op_2") (xs:=[v3.val,v4.val,v6.val]) r224 marker224 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_binary_op_2_3 v3 v4 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 entry _result origin prior => by
    have i3 : (@F.expr_binary_op_2_3 v3 v4 (@F.ret_2 .t_value v1 v5)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v5 (Site.first (Site.rest (Site.rest (Site.inputs "expr_binary_op_2" [v3.val,v4.val,(@F.ret_2 .t_value v1 v5).val] i3))))).mp (availableSlot ((readNode (k:="expr_binary_op_2") (xs:=[v3.val,v4.val,(@F.ret_2 .t_value v1 v5).val]) r224 marker224 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_binary_op_2" [v3.val,v4.val,(@F.ret_2 .t_value v1 v5).val] i3)))))
    have p1 : Post base (.expr v1 v2 (F.expr_binary_op_3_3 v3 v4 v5) v6) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.expr_binary_op_3_3 v3 v4 v5) v6) := ⟨z3, (.inl (neutral (k:="expr_binary_op_3") (xs:=[v3.val,v4.val,v5.val]) r225 marker225))⟩
    have d1 : Return base (.expr v1 v2 (F.expr_binary_op_3_3 v3 v4 v5) v6) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_primitive_auto_1 v2) (F.spec_to_primitive_auto_1 v3)) v4) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_primitive_auto_1 v2) (F.spec_to_primitive_auto_1 v3)) v4) := ⟨origin.1, (.inl ((node (k:="spec_convert_twice") (xs:=[(@F.spec_to_primitive_auto_1 v2).val,(@F.spec_to_primitive_auto_1 v3).val]) r669 marker669 p1.1.2.2).mpr ⟨trivial, (Reach.auto v2 (Site.first (Site.inputs "spec_convert_twice" [(@F.spec_to_primitive_auto_1 v2).val,(@F.spec_to_primitive_auto_1 v3).val] p1.1.2.2))), (Reach.auto v3 (Site.first (Site.rest (Site.inputs "spec_convert_twice" [(@F.spec_to_primitive_auto_1 v2).val,(@F.spec_to_primitive_auto_1 v3).val] p1.1.2.2)))), trivial⟩))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_primitive_auto_1 v2) (F.spec_to_primitive_auto_1 v3)) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_binary_op_add_1_1 v4) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_binary_op_add_1_1 v4) v5) := ⟨origin.1, (.inl ((node (k:="expr_binary_op_add_1") (xs:=[v4.val]) r226 marker226 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_binary_op_add_1_1 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.expr_binary_op_add_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.sym42 .t_value .t_value v3 v4) (Site.first (Site.inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3))).mp (availableSlot ((readNode (k:="expr_binary_op_add_1") (xs:=[(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val]) r226 marker226 i3) origin.2).1 (Site.first (Site.inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3)))
    have p2 : Post base (.spec v1 v2 (F.spec_convert_twice_2 (F.spec_to_string_1 v3) (F.spec_to_string_1 v4)) v5) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_convert_twice_2 (F.spec_to_string_1 v3) (F.spec_to_string_1 v4)) v5) := ⟨z3, (.inl ((node (k:="spec_convert_twice") (xs:=[(@F.spec_to_string_1 v3).val,(@F.spec_to_string_1 v4).val]) r669 marker669 p2.1.2.2).mpr ⟨trivial, (neutral (k:="spec_to_string") (xs:=[v3.val]) r898 marker898), (neutral (k:="spec_to_string") (xs:=[v4.val]) r898 marker898), trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_convert_twice_2 (F.spec_to_string_1 v3) (F.spec_to_string_1 v4)) v5) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.expr_binary_op_add_string_1_1 v5) v6) := later prior
    have h3 : Entry base (.expr v1 v2 (F.expr_binary_op_add_string_1_1 v5) v6) := ⟨z3, (.inl ((node (k:="expr_binary_op_add_string_1") (xs:=[v5.val]) r227 marker227 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.expr_binary_op_add_string_1_1 v5) v6) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 _g1 entry result origin _prior => by
    have i3 : (@F.expr_binary_op_add_string_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4))) (Site.first (Site.inputs "expr_binary_op_add_string_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))).val] i3))).mp (availableSlot ((readNode (k:="expr_binary_op_add_string_1") (xs:=[(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))).val]) r227 marker227 i3) origin.2).1 (Site.first (Site.inputs "expr_binary_op_add_string_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_string_1 v3)) (@F.value_prim_1 (@F.prim_string_1 v4)))).val] i3)))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v5)))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 _g1 entry _result origin prior => by
    have i3 : (@F.expr_binary_op_add_1_1 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.sym42 .t_value .t_value v3 v4) (Site.first (Site.inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3))).mp (availableSlot ((readNode (k:="expr_binary_op_add_1") (xs:=[(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val]) r226 marker226 i3) origin.2).1 (Site.first (Site.inputs "expr_binary_op_add_1" [(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value v3 v4)).val] i3)))
    have p2 : Post base (.spec v1 v2 (F.spec_convert_twice_2 (F.spec_to_number_1 v3) (F.spec_to_number_1 v4)) v5) := firstChild prior
    have h2 : Entry base (.spec v1 v2 (F.spec_convert_twice_2 (F.spec_to_number_1 v3) (F.spec_to_number_1 v4)) v5) := ⟨z3, (.inl ((node (k:="spec_convert_twice") (xs:=[(@F.spec_to_number_1 v3).val,(@F.spec_to_number_1 v4).val]) r669 marker669 p2.1.2.2).mpr ⟨trivial, (neutral (k:="spec_to_number") (xs:=[v3.val]) r891 marker891), (neutral (k:="spec_to_number") (xs:=[v4.val]) r891 marker891), trivial⟩))⟩
    have d2 : Return base (.spec v1 v2 (F.spec_convert_twice_2 (F.spec_to_number_1 v3) (F.spec_to_number_1 v4)) v5) := p2.2.2 h2
    have p3 : Post base (.expr v1 v2 (F.expr_puremath_op_1_2 (F.JsNumber_add_0) v5) v6) := later prior
    have h3 : Entry base (.expr v1 v2 (F.expr_puremath_op_1_2 (F.JsNumber_add_0) v5) v6) := ⟨z3, (.inl ((node (k:="expr_puremath_op_1") (xs:=[(@F.JsNumber_add_0).val,v5.val]) r274 marker274 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v1 v2 (F.expr_puremath_op_1_2 (F.JsNumber_add_0) v5) v6) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun v0 v1 _v2 v3 v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_number_1 v4) (F.spec_to_number_1 v5)) v6) := firstChild prior
    have h2 : Entry base (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_number_1 v4) (F.spec_to_number_1 v5)) v6) := ⟨origin.1, (.inl ((node (k:="spec_convert_twice") (xs:=[(@F.spec_to_number_1 v4).val,(@F.spec_to_number_1 v5).val]) r669 marker669 p2.1.2.2).mpr ⟨trivial, (neutral (k:="spec_to_number") (xs:=[v4.val]) r891 marker891), (neutral (k:="spec_to_number") (xs:=[v5.val]) r891 marker891), trivial⟩))⟩
    have d2 : Return base (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_number_1 v4) (F.spec_to_number_1 v5)) v6) := p2.2.2 h2
    have p3 : Post base (.expr v0 v1 (F.expr_puremath_op_1_2 v3 v6) v7) := later prior
    have h3 : Entry base (.expr v0 v1 (F.expr_puremath_op_1_2 v3 v6) v7) := ⟨origin.1, (.inl ((node (k:="expr_puremath_op_1") (xs:=[v3.val,v6.val]) r274 marker274 p3.1.2.2).mpr ⟨fun _ => d2, trivial⟩))⟩
    have d3 : Return base (.expr v0 v1 (F.expr_puremath_op_1_2 v3 v6) v7) := p3.2.2 h3
    exact ⟨d3, twoMore h2 h3⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 _g1 entry result origin _prior => by
    have i3 : (@F.expr_puremath_op_1_2 v3 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6))) (Site.first (Site.rest (Site.inputs "expr_puremath_op_1" [v3.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6)))).val] i3)))).mp (availableSlot ((readNode (k:="expr_puremath_op_1") (xs:=[v3.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6)))).val]) r274 marker274 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_puremath_op_1" [v3.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 (@F.prim_number_1 v5)) (@F.value_prim_1 (@F.prim_number_1 v6)))).val] i3))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v4)))) result).mpr z3), noMore⟩)
  (fun _v0 v1 v2 _v3 v4 v5 v6 v7 v8 v9 _g1 _g2 _entry _result origin prior => by
    have p3 : Post base (.spec v1 v2 (F.alt1 v5 v6) v8) := firstChild prior
    have h3 : Entry base (.spec v1 v2 (F.alt1 v5 v6) v8) := ⟨origin.1, (.inl (Reach.alt1 v5 v6 p3.1.2.2))⟩
    have d3 : Return base (.spec v1 v2 (F.alt1 v5 v6) v8) := p3.2.2 h3
    have p4 : Post base (.expr v1 v2 (F.expr_shift_op_1_3 v4 v8 v7) v9) := later prior
    have h4 : Entry base (.expr v1 v2 (F.expr_shift_op_1_3 v4 v8 v7) v9) := ⟨origin.1, (.inl ((node (k:="expr_shift_op_1") (xs:=[v4.val,v8.val,v7.val]) r275 marker275 p4.1.2.2).mpr ⟨fun _ => d3, trivial⟩))⟩
    have d4 : Return base (.expr v1 v2 (F.expr_shift_op_1_3 v4 v8 v7) v9) := p4.2.2 h4
    exact ⟨d4, twoMore h3 h4⟩)
  (fun _v0 v1 v2 v3 v4 v5 v6 v7 entry _result origin prior => by
    have i3 : (@F.expr_shift_op_1_3 v3 (@F.ret_2 .t_int v1 v4) v5).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.inputs "expr_shift_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3)))).mp (availableSlot ((readNode (k:="expr_shift_op_1") (xs:=[v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val]) r275 marker275 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_shift_op_1" [v3.val,(@F.ret_2 .t_int v1 v4).val,v5.val] i3))))
    have p1 : Post base (.spec v1 v2 (F.spec_to_uint32_1 v5) v6) := firstChild prior
    have h1 : Entry base (.spec v1 v2 (F.spec_to_uint32_1 v5) v6) := ⟨z3, (.inl (neutral (k:="spec_to_uint32") (xs:=[v5.val]) r901 marker901))⟩
    have d1 : Return base (.spec v1 v2 (F.spec_to_uint32_1 v5) v6) := p1.2.2 h1
    have p2 : Post base (.expr v1 v2 (F.expr_shift_op_2_3 v3 v4 v6) v7) := later prior
    have h2 : Entry base (.expr v1 v2 (F.expr_shift_op_2_3 v3 v4 v6) v7) := ⟨z3, (.inl ((node (k:="expr_shift_op_2") (xs:=[v3.val,v4.val,v6.val]) r276 marker276 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v1 v2 (F.expr_shift_op_2_3 v3 v4 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 v5 v6 _g1 entry result origin _prior => by
    have i3 : (@F.expr_shift_op_2_3 v5 v3 (@F.ret_2 .t_int v1 v4)).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 v4 (Site.first (Site.rest (Site.rest (Site.inputs "expr_shift_op_2" [v5.val,v3.val,(@F.ret_2 .t_int v1 v4).val] i3))))).mp (availableSlot ((readNode (k:="expr_shift_op_2") (xs:=[v5.val,v3.val,(@F.ret_2 .t_int v1 v4).val]) r276 marker276 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_shift_op_2" [v5.val,v3.val,(@F.ret_2 .t_int v1 v4).val] i3)))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_number_1 v6)))) result).mpr z3), noMore⟩)
  (fun v0 v1 v2 v3 _v4 v5 v6 v7 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.expr_inequality_op_1_4 v5 v6 v2 v3) v7) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.expr_inequality_op_1_4 v5 v6 v2 v3) v7) := ⟨origin.1, (.inl (neutral (k:="expr_inequality_op_1") (xs:=[v5.val,v6.val,v2.val,v3.val]) r251 marker251))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_inequality_op_1_4 v5 v6 v2 v3) v7) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 v6 v7 _entry _result origin prior => by
    have p1 : Post base (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_primitive_auto_1 v2) (F.spec_to_primitive_auto_1 v3)) v6) := firstChild prior
    have h1 : Entry base (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_primitive_auto_1 v2) (F.spec_to_primitive_auto_1 v3)) v6) := ⟨origin.1, (.inl ((node (k:="spec_convert_twice") (xs:=[(@F.spec_to_primitive_auto_1 v2).val,(@F.spec_to_primitive_auto_1 v3).val]) r669 marker669 p1.1.2.2).mpr ⟨trivial, (Reach.auto v2 (Site.first (Site.inputs "spec_convert_twice" [(@F.spec_to_primitive_auto_1 v2).val,(@F.spec_to_primitive_auto_1 v3).val] p1.1.2.2))), (Reach.auto v3 (Site.first (Site.rest (Site.inputs "spec_convert_twice" [(@F.spec_to_primitive_auto_1 v2).val,(@F.spec_to_primitive_auto_1 v3).val] p1.1.2.2)))), trivial⟩))⟩
    have d1 : Return base (.spec v0 v1 (F.spec_convert_twice_2 (F.spec_to_primitive_auto_1 v2) (F.spec_to_primitive_auto_1 v3)) v6) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_inequality_op_2_3 v4 v5 v6) v7) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_inequality_op_2_3 v4 v5 v6) v7) := ⟨origin.1, (.inl ((node (k:="expr_inequality_op_2") (xs:=[v4.val,v5.val,v6.val]) r252 marker252 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_inequality_op_2_3 v4 v5 v6) v7) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 _v2 v3 v4 _v5 _v6 _v7 v8 v9 v10 _g1 _g2 _g3 entry result origin _prior => by
    have i3 : (@F.expr_inequality_op_2_3 v9 v10 (@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.returned v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4)) (Site.first (Site.rest (Site.rest (Site.inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3))))).mp (availableSlot ((readNode (k:="expr_inequality_op_2") (xs:=[v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val]) r252 marker252 i3) origin.2).1 (Site.first (Site.rest (Site.rest (Site.inputs "expr_inequality_op_2" [v9.val,v10.val,(@F.ret_2 (.pair .t_value .t_value) v1 (@F.sym42 .t_value .t_value (@F.value_prim_1 v3) (@F.value_prim_1 v4))).val] i3)))))
    exact ⟨((Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 v8))) result).mpr z3), noMore⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_object_has_instance_2 v3 v2) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_object_has_instance_2 v3 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_object_has_instance") (xs:=[v3.val,v2.val]) r839 marker839))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_object_has_instance_2 v3 v2) v4) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  (fun v0 v1 _v2 _v3 v4 _g1 _entry _result origin prior => by
    have p2 : Post base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := firstChild prior
    have h2 : Entry base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := ⟨origin.1, (.inl (neutral (k:="spec_error") (xs:=[(@F.native_error_type_0).val]) r718 marker718))⟩
    have d2 : Return base (.expr v0 v1 (F.spec_error_1 (F.native_error_type_0)) v4) := p2.2.2 h2
    exact ⟨d2, oneMore h2⟩)
  (fun v0 v1 v2 v3 v4 v5 _entry _result origin prior => by
    have p1 : Post base (.expr v0 v1 (F.spec_to_string_1 v2) v4) := firstChild prior
    have h1 : Entry base (.expr v0 v1 (F.spec_to_string_1 v2) v4) := ⟨origin.1, (.inl (neutral (k:="spec_to_string") (xs:=[v2.val]) r898 marker898))⟩
    have d1 : Return base (.expr v0 v1 (F.spec_to_string_1 v2) v4) := p1.2.2 h1
    have p2 : Post base (.expr v0 v1 (F.expr_binary_op_in_1_2 v3 v4) v5) := later prior
    have h2 : Entry base (.expr v0 v1 (F.expr_binary_op_in_1_2 v3 v4) v5) := ⟨origin.1, (.inl ((node (k:="expr_binary_op_in_1") (xs:=[v3.val,v4.val]) r229 marker229 p2.1.2.2).mpr ⟨fun _ => d1, trivial⟩))⟩
    have d2 : Return base (.expr v0 v1 (F.expr_binary_op_in_1_2 v3 v4) v5) := p2.2.2 h2
    exact ⟨d2, twoMore h1 h2⟩)
  (fun _v0 v1 v2 v3 v4 v5 entry _result origin prior => by
    have i3 : (@F.expr_binary_op_in_1_2 v3 (@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))))).val.ok = true := entry.2.2
    have z3 : Retains base v1.val := (Reach.outState v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4)))) (Site.first (Site.rest (Site.inputs "expr_binary_op_in_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3)))).mp (availableSlot ((readNode (k:="expr_binary_op_in_1") (xs:=[v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val]) r229 marker229 i3) origin.2).1 (Site.first (Site.rest (Site.inputs "expr_binary_op_in_1" [v3.val,(@F.out_ter_2 v1 (@F.res_normal_1 (@F.resvalue_value_1 (@F.value_prim_1 (@F.prim_string_1 v4))))).val] i3))))
    have p1 : Post base (.expr v1 v2 (F.spec_object_has_prop_2 v3 v4) v5) := firstChild prior
    have h1 : Entry base (.expr v1 v2 (F.spec_object_has_prop_2 v3 v4) v5) := ⟨z3, (.inl (neutral (k:="spec_object_has_prop") (xs:=[v3.val,v4.val]) r841 marker841))⟩
    have d1 : Return base (.expr v1 v2 (F.spec_object_has_prop_2 v3 v4) v5) := p1.2.2 h1
    exact ⟨d1, oneMore h1⟩)
  step

end JsProof.JSCert.Typed.Reach
