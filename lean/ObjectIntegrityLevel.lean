import ObjectDefineOwn
import ObjectKeys

/-! ECMA-262 (2025) §§7.3.15–16. Sealing clears configurable. Freezing
also clears writable on data properties. Accessor identities and both
kinds of keys survive. None of these operations calls an accessor. -/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.Integrity

open Properties

inductive Level where
  | sealed | frozen
  deriving Repr, DecidableEq, Lean.ToExpr

def fixed : Fields := { configurable := some false }

def patch : Level → Descriptor → Fields
  | .frozen, .data .. => { fixed with writable := some false }
  | _, _ => fixed

def restrict : Level → Descriptor → Descriptor
  | .sealed, .data v w e _ => .data v w e false
  | .frozen, .data v _ e _ => .data v false e false
  | _, .accessor get set e _ => .accessor get set e false

def passes : Level → Descriptor → Bool
  | .frozen, .data _ w _ c => !c && !w
  | _, d => !d.configurable

def Satisfies (level : Level) (d : Descriptor) : Prop :=
  d.configurable = false ∧
    match level, d with
    | .frozen, .data _ w .. => w = false
    | _, _ => True

theorem passes_iff (level : Level) (d : Descriptor) :
    passes level d = true ↔ Satisfies level d := by
  cases level <;> cases d <;>
    simp only [passes,Satisfies,Descriptor.configurable,Bool.and_eq_true,Bool.not_eq_true',and_true]

theorem restrict_ok (level : Level) (d : Descriptor) : Satisfies level (restrict level d) := by
  cases level <;> cases d <;> exact ⟨rfl,by first | trivial | rfl⟩

theorem restrict_idempotent (level : Level) (d : Descriptor) :
    restrict level (restrict level d) = restrict level d := by
  cases level <;> cases d <;> rfl

theorem frozen_after_sealed (d : Descriptor) :
    restrict .frozen (restrict .sealed d) = restrict .frozen d := by
  cases d <;> rfl

theorem accessor_unchanged (level : Level) (get set : Option ObjectId) (en c : Bool) :
    restrict level (.accessor get set en c) = .accessor get set en false := by
  cases level <;> rfl

theorem patch_merge (level : Level) (d : Descriptor) :
    (patch level d).valid = true ∧ (patch level d).merge d = restrict level d := by
  cases level <;> cases d <;> exact ⟨rfl,rfl⟩

theorem permitted (level : Level) (d : Descriptor) :
    Properties.Permitted d (restrict level d) := by
  right
  cases d with
  | data v w e c =>
    cases level <;> cases w <;> exact ⟨⟨rfl,rfl⟩,by first | exact .inl rfl | exact .inr ⟨rfl,rfl⟩⟩
  | accessor =>
    cases level <;> exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem define_key {o : Object} {k : Key} {d : Descriptor} (hit : o.own k = some d) (level : Level) :
    define o k (patch level d) = some (install o k (restrict level d)) := by
  rw [update_iff hit,(patch_merge level d).2]
  exact ⟨(patch_merge level d).1,permitted level d,rfl⟩

def protect (level : Level) (o : Object) : Object :=
  { o with extensible := false, properties := o.properties.map (fun (k,d) => (k,restrict level d)) }

theorem preserves (level : Level) (o : Object) :
    (protect level o).prototype = o.prototype ∧ (protect level o).extensible = false ∧
      (protect level o).creationOrder = o.creationOrder := by
  refine ⟨rfl,rfl,?_⟩
  change List.map _ (List.map _ o.properties) = _
  rw [List.map_map]
  rfl

theorem own (level : Level) (o : Object) (k : Key) :
    (protect level o).own k = (o.own k).map (restrict level) := by
  obtain ⟨proto,ext,props⟩ := o
  induction props with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨name,desc⟩ := entry
    let tail : Object := ⟨proto,ext,rest⟩
    change (if k = name then some (restrict level desc) else (protect level tail).own k) =
      (if k = name then some desc else tail.own k).map (restrict level)
    split
    · rfl
    · exact ih

theorem ownKeys (level : Level) (o : Object) :
    (protect level o).ownKeys = o.ownKeys := by
  unfold Object.ownKeys
  rw [(preserves level o).2.2]

theorem unique (level : Level) {o : Object} (distinct : o.Unique) : (protect level o).Unique := by
  rw [Object.Unique,(preserves level o).2.2]
  exact distinct

private theorem twice (level : Level) (entries : List (Key × Descriptor)) :
    (entries.map (fun (k,d) => (k,restrict level d))).map (fun (k,d) => (k,restrict level d)) =
      entries.map (fun (k,d) => (k,restrict level d)) := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨k,d⟩ := e
    simp only [List.map_cons,restrict_idempotent,ih]

theorem idempotent (level : Level) (o : Object) :
    protect level (protect level o) = protect level o := by
  obtain ⟨p,e,xs⟩ := o
  exact congrArg (Object.mk p false) (twice level xs)

end JsProof.Objects.Integrity
