import JPreservationLocalSeed
import JPreservationShapeResult

/-!
Property and environment references are not interchangeable. The
raw representation also shares the result-value slot with JS values.
Keep these eliminations separate from the operation using the reference.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

def reference (l k : T) (strict : Bool) :=
  T.node "ref" [.node "ref_base_type_env_loc" [l],k,flag strict]

structure Place (s l k : T) : Prop where
  state : StateOK s
  live : Bound (s.atN 1) l
  name : Name k

theorem Cell.place (h : Cell s l d k free v) : Place s l k := ⟨h.state,h.live,h.name⟩

theorem Place.later (h : Place s l k) (next : StateOK t) (frame : Later s t) : Place t l k :=
  ⟨next,frame.environment _ h.live,h.name⟩

theorem Place.valid (h : Place s l k) (strict : Bool) :
    Reference s (reference l k strict) := .env strict h.live h.name

theorem Place.live_key (h : Place s l k) : l.ok = true := h.state.env_clean h.live

def Place.ptr (h : Place s l k) : E .t_env_loc :=
  ⟨l,by obtain ⟨i,rfl⟩ := h.state.env_index h.live; exact .envId i⟩

def Place.key (h : Place s l k) : E .t_string := ⟨k,h.name.typed⟩

def Place.ref (h : Place s l k) (strict : Bool) : E .t_ref :=
  ⟨_,(h.valid strict).typed h.state⟩

theorem Place.clean (h : Place s l k) (strict : Bool) : (reference l k strict).ok = true :=
  (h.valid strict).clean h.state

theorem Place.built (h : Place s l k) (strict : Bool) :
    op {} "ref_create_env_loc" [l,k,flag strict] = reference l k strict :=
  compute_eq r456 (three_ok h.live_key h.name.clean (Branch.boolean_clean strict)) rfl

theorem Place.projections (h : Place s l k) (strict : Bool) :
    op {} "ref_base" [reference l k strict] = .node "ref_base_type_env_loc" [l] ∧
    op {} "ref_name" [reference l k strict] = k ∧
    op {} "ref_strict" [reference l k strict] = flag strict :=
  ⟨compute_eq r453 (single_ok (h.clean strict)) rfl,
    compute_eq r463 (single_ok (h.clean strict)) rfl,compute_eq r464 (single_ok (h.clean strict)) rfl⟩

theorem Place.base (h : Place s l k) (strict : Bool) :
    F.ref_base_1 (h.ref strict) = F.ref_base_type_env_loc_1 h.ptr :=
  Subtype.ext ((h.projections strict).1.trans (node_eq r454 (single_ok h.live_key)).symm)

theorem Place.box (h : Place s l k) (strict : Bool) :
    (F.resvalue_ref_1 (h.ref strict)).val = reference l k strict :=
  compute_eq (k := "resvalue_ref") r484 (single_ok (h.clean strict)) rfl

theorem Place.unbox (h : Place s l k) {x : E .t_ref}
    (slot : (F.resvalue_ref_1 x).val = reference l k strict) : x.val = reference l k strict := by
  have ok : x.val.ok = true := single_arg (k := "resvalue_ref")
    (by rw [show op {} "resvalue_ref" [x.val] = _ from slot]; exact h.clean _)
  obtain ⟨a,b,c,eq⟩ : ∃ a b c, x.val = .node "ref" [a,units b,flag c] := Stored.typed x.property ok
  change op {} "resvalue_ref" [x.val] = _ at slot
  rw [compute_eq (v := asVal x.val) r484 (single_ok ok) rfl,eq] at slot
  exact eq.trans slot

theorem Place.distinct (h : Place s l k) {x : E .t_value}
    (slot : (F.resvalue_value_1 x).val = reference l k strict) : False := by
  have ok : x.val.ok = true := single_arg (k := "resvalue_value")
    (by rw [show op {} "resvalue_value" [x.val] = _ from slot]; exact h.clean _)
  obtain ⟨v,eq⟩ : ∃ v, x.val = .val v := Stored.typed x.property ok
  change op {} "resvalue_value" [x.val] = _ at slot
  rw [compute_eq (v := asVal x.val) r485 (single_ok ok) rfl,eq] at slot
  cases slot

theorem Place.no_property (h : Place s l k) {x : E .t_ref}
    (slot : (F.resvalue_ref_1 x).val = reference l k strict) (prop : holds (F.ref_is_property_1 x)) :
    False := by
  change op {} "ref_is_property" [x.val] = yes at prop
  rw [h.unbox slot,compute_eq (v := no) r460 (single_ok (h.clean strict)) rfl] at prop
  cases prop

theorem Place.resolved (h : Place s l k) {x : E .t_ref}
    (slot : (F.resvalue_ref_1 x).val = reference l k strict) (test : holds (F.ref_is_unresolvable_1 x)) :
    False := by
  change op {} "ref_is_unresolvable" [x.val] = yes at test
  rw [h.unbox slot,compute_eq (v := no) r461 (single_ok (h.clean strict)) rfl] at test
  cases test

theorem Place.matches {x : E .t_ref} {env : E .t_env_loc} (h : Place s l k)
    (slot : (F.resvalue_ref_1 x).val = reference l k strict)
    (base : F.ref_base_1 x = F.ref_base_type_env_loc_1 env) :
    env.val = l ∧ (F.ref_name_1 x).val = k ∧ (F.ref_strict_1 x).val = flag strict := by
  have refEq : x = h.ref strict := Subtype.ext (h.unbox slot)
  rw [refEq] at base ⊢
  have hit := (congrArg Subtype.val base.symm).trans (h.projections strict).1
  exact ⟨singleton (unwrap r454 hit).2,(h.projections strict).2⟩

end JsProof.JSCert.Typed.Invariant.Local
