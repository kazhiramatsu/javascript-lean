import JPreservationPredict
import JSiteTyped

/-!
The object reference projections used by GetValue and PutValue.
The object address and key are not reconstructed from the outcome of
an access. All of the premises here concern the incoming reference.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRef
open Concrete Total Total.Heap Values Window
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {i : Nat} {word : Text} {strict : Bool} {r : E .t_ref}
  {l : E .t_object_loc}

def raw (i : Nat) (word : Text) (strict : Bool) :=
  T.node "ref" [.node "ref_base_type_value" [loc i],units word,flag strict]

theorem clean (i : Nat) (word : Text) (strict : Bool) : (raw i word strict).ok = true := by
  simp [raw,loc,units,flag,T.ok]

theorem created {v : E .t_value} {k : E .t_string} {b : E .t_bool}
    (addr : v.val = loc i) (name : k.val = units word) (mode : b.val = flag strict) :
    (F.ref_create_value_3 v k b).val = raw i word strict := by
  change op {} "ref_create_value" [v.val,k.val,b.val] = _
  rw [addr,name,mode]
  exact compute_eq r457 (by simp [loc,units,flag,T.ok]) rfl

theorem box (h : r.val = raw i word strict) :
    (F.resvalue_ref_1 r).val = raw i word strict := by
  change op {} "resvalue_ref" [r.val] = _
  rw [h]
  exact compute_eq r484 (by simp [clean]) rfl

theorem recover (h : (F.resvalue_ref_1 r).val = raw i word strict) :
    r.val = raw i word strict := by
  change op {} "resvalue_ref" [r.val] = .node "ref" _ at h
  have ok := Site.inputs "resvalue_ref" [r.val] (by rw [h]; exact clean _ _ _)
  rw [compute_eq (v:=asVal r.val) r484 ok rfl] at h
  obtain ⟨a,k,b,eq⟩ := Stored.typed r.property (Site.first ok)
  rw [eq] at h
  exact eq.trans h

theorem distinct {v : E .t_value} : (F.resvalue_value_1 v).val ≠ raw i word strict := by
  intro h
  change op {} "resvalue_value" [v.val] = .node "ref" _ at h
  have ok := Site.inputs "resvalue_value" [v.val] (by rw [h]; exact clean _ _ _)
  obtain ⟨x,eq⟩ := Stored.typed v.property (Site.first ok)
  rw [compute_eq (v:=asVal v.val) r485 ok rfl,eq] at h
  cases h

theorem property (h : r.val = raw i word strict) : holds (F.ref_is_property_1 r) := by
  change op {} "ref_is_property" [r.val] = yes
  rw [h]
  exact compute_eq r460 (by simp [clean]) rfl

theorem nonprimitive (h : r.val = raw i word strict) :
    ¬ holds (F.ref_has_primitive_base_1 r) := by
  change op {} "ref_has_primitive_base" [r.val] ≠ yes
  rw [h,compute_eq (v:=no) r458 (by simp [clean]) rfl]
  intro eq
  cases eq

theorem resolved (h : r.val = raw i word strict) :
    ¬ holds (F.ref_is_unresolvable_1 r) := by
  change op {} "ref_is_unresolvable" [r.val] ≠ yes
  rw [h,compute_eq (v:=no) r461 (by simp [clean]) rfl]
  intro eq
  cases eq

theorem key (h : r.val = raw i word strict) : (F.ref_name_1 r).val = units word := by
  change op {} "ref_name" [r.val] = _
  rw [h]
  exact compute_eq r463 (by simp [clean]) rfl

theorem mode (h : r.val = raw i word strict) : (F.ref_strict_1 r).val = flag strict := by
  change op {} "ref_strict" [r.val] = _
  rw [h]
  exact compute_eq r464 (by simp [clean]) rfl

theorem base_eq (h : r.val = raw i word strict) :
    (F.ref_base_1 r).val = .node "ref_base_type_value" [loc i] := by
  change op {} "ref_base" [r.val] = _
  rw [h]
  exact compute_eq r453 (by simp [clean]) rfl

theorem no_env {env : E .t_env_loc} (h : r.val = raw i word strict) :
    F.ref_base_1 r ≠ F.ref_base_type_env_loc_1 env := by
  intro eq
  have wrong := (congrArg Subtype.val eq.symm).trans (base_eq h)
  exact (by decide : "ref_base_type_env_loc" ≠ "ref_base_type_value") (unwrap r454 wrong).1

theorem base (h : r.val = raw i word strict) (a : l.val = loc i) :
    F.ref_base_1 r = F.ref_base_type_value_1 l := by
  apply Subtype.ext
  rw [base_eq h]
  change _ = op {} "ref_base_type_value" [op {} "value_object" [l.val]]
  rw [a,compute_eq (v:=loc i) (xs:=[loc i]) r1015 (by simp [loc,T.ok]) rfl]
  exact (node_eq r455 (by simp [loc,T.ok])).symm

theorem location (h : r.val = raw i word strict)
    (b : F.ref_base_1 r = F.ref_base_type_value_1 l) : l.val = loc i := by
  have arg := singleton (unwrap r455 ((congrArg Subtype.val b.symm).trans (base_eq h))).2
  change op {} "value_object" [l.val] = loc i at arg
  have ok := Site.inputs "value_object" [l.val] (show (op {} "value_object" [l.val]).ok = true by
    rw [arg]; simp [loc,T.ok])
  obtain ⟨j,eq⟩ := Stored.typed l.property (Site.first ok)
  rw [compute_eq (v:=asVal l.val) r1015 ok rfl,eq] at arg
  exact eq.trans arg

end JsProof.JSCert.Typed.Invariant.PropertyRef
