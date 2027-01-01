import JSiteDataAccessText

/-!
RequireObjectCoercible on an object returns a normal empty result.
A property name whose value has already been obtained is not inspected
until after that check.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRef
open Concrete Total Total.Heap Values Window
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s m t : State} {cfg : Input} {ctx : Typed.Context} {i : Nat} {word : Text}
  {strict : Bool} {code : E .t_ext_expr} {out : E .t_out}

theorem not_nullish {x : E .t_value} (h : x.val = loc i) :
    ¬ (x = F.prim_undef_0 ∨ x = F.prim_null_0) := by
  rintro (eq|eq) <;> subst x
  · change op {} "value_prim" [op {} "prim_undef" []] = loc i at h
    rw [compute_eq (k:="prim_undef") (xs:=[]) (v:=undef) r441 rfl rfl,
      compute_eq (v:=undef) (xs:=[undef]) r1016 (by simp [Concrete.undef,T.ok]) rfl] at h
    cases h
  · change op {} "value_prim" [op {} "prim_null" []] = loc i at h
    rw [compute_eq (k:="prim_null") (xs:=[]) (v:=nullV) r438 rfl rfl,
      compute_eq (v:=nullV) (xs:=[nullV]) r1016 (by simp [nullV,T.ok]) rfl] at h
    cases h

theorem void_eq (hs : s.val.ok = true) :
    (F.out_void_1 s).val = normalOut s.val emptyRV :=
  compute_eq (k:="out_void") (xs:=[s.val]) r380 (single_ok hs) rfl

theorem unvoid (eq : (F.out_void_1 s).val = normalOut m.val emptyRV) : s = m := by
  have ok := Site.first (node_inputs (k:="out_void") (xs:=[s.val]) eq)
  exact Subtype.ext (pair_args (T.node.inj ((void_eq ok).symm.trans eq)).2).1

theorem coercible_only (hs : s.val.ok = true)
    (run : Execution.Derives cfg (.expr s ctx code out))
    (shape : code.val = .node "spec_check_object_coercible" [loc i]) :
    out.val = normalOut s.val emptyRV := by
  cases Access.at_spec_check_object_coercible run shape (Script.Global.quiet rfl) with
  | red_spec_check_object_coercible_undef_or_null _ _ value _ test _ =>
    exact False.elim (not_nullish (x:=value) (singleton (unwrap r657 shape).2) test)
  | red_spec_check_object_coercible_return _ _ _ _ => exact void_eq hs

theorem emit_ref {r : E .t_ref} (hs : s.val.ok = true)
    (h : r.val = raw i word strict) :
    (F.out_ter_2 s r).val = normalOut s.val (raw i word strict) := by
  change op {} "out_ter" [s.val,op {} "res_normal" [(F.resvalue_ref_1 r).val]] = _
  rw [box h,compute_eq (v:=result "normal" (raw i word strict)) (xs:=[raw i word strict]) r472
    (single_ok (clean _ _ _)) rfl]
  exact compute_eq r379 (both_ok hs (by simp [result,atom,emptyLab,T.ok,asVal,raw,loc,units,flag])) rfl

end JsProof.JSCert.Typed.Invariant.PropertyRef
