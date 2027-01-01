import JSiteDataAccessSelect
import JSiteDataRefStmt

/-!
Inverting the conversion of a key that is already a string. An object
cannot stand in for it under the typed embedding.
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

theorem string_value {k : E .t_string} (h : k.val = units word) :
    (F.value_prim_1 (F.prim_string_1 k)).val = units word := by
  change op {} "value_prim" [op {} "prim_string" [k.val]] = _
  rw [h,compute_eq (v:=units word) (xs:=[units word]) r440 (by simp [units,T.ok]) rfl]
  exact compute_eq r1016 (by simp [units,T.ok]) rfl

theorem string_name {k : E .t_string}
    (h : (F.value_prim_1 (F.prim_string_1 k)).val = units word) :
    k.val = units word := by
  have ready := Site.inputs "value_prim" [(F.prim_string_1 k).val] ((congrArg T.ok h).trans (by simp [units,T.ok]))
  have ok := single_arg (k:="prim_string") (v:=k.val) (Site.first ready)
  obtain ⟨u,eq⟩ := Stored.typed k.property ok
  exact eq.trans ((string_value eq).symm.trans h)

theorem primitive_name {p : E .t_prim}
    (h : (F.value_prim_1 p).val = units word) : p.val = units word := by
  have ready := Site.inputs "value_prim" [p.val] ((congrArg T.ok h).trans (by simp [units,T.ok]))
  obtain ⟨d,eq⟩ := Stored.typed p.property (Site.first ready)
  change op {} "value_prim" [p.val] = _ at h
  rw [compute_eq (v:=asVal p.val) r1016 ready rfl,eq] at h
  exact eq.trans h

theorem no_object_name (a : E .t_object_loc) (word : Text) :
    (F.value_object_1 a).val ≠ units word := by
  intro h
  have ready := Site.inputs "value_object" [a.val] ((congrArg T.ok h).trans (by simp [units,T.ok]))
  obtain ⟨n,eq⟩ := Stored.typed a.property (Site.first ready)
  change op {} "value_object" [a.val] = _ at h
  rw [compute_eq (v:=asVal a.val) r1015 ready rfl,eq] at h
  cases h

theorem convert_string {p : E .t_prim} (h : p.val = units word) :
    (F.convert_prim_to_string_1 p).val = units word := by
  change op {} "convert_prim_to_string" [p.val] = _
  rw [h]
  exact compute_eq r153 (by simp [units,T.ok]) rfl

theorem cast_only (hs : s.val.ok = true)
    (run : Execution.Derives cfg (.expr s ctx code out))
    (shape : code.val = .node "spec_to_string" [units word]) :
    out.val = normalOut s.val (units word) := by
  cases Access.at_spec_to_string run shape (Script.Global.quiet rfl) with
  | red_spec_to_string_object _ _ a _ _ _ _ =>
    exact False.elim (no_object_name a word (singleton (unwrap r898 shape).2))
  | red_spec_to_string_prim _ _ p k eq =>
    have value := primitive_name (p:=p) (singleton (unwrap r898 shape).2)
    subst k
    exact out_eq hs (string_value (convert_string value))

end JsProof.JSCert.Typed.Invariant.PropertyRef
