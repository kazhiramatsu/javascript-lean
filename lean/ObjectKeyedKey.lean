import ObjectArraySearchProbe

/-!
ECMA-262 (2025) sections 9.13 and 24.5.1. Strong collections canonicalize
keys and then use SameValue. Weak collections admit objects and symbols
not interned through the global registry. A well-known symbol is not a
registered symbol. Its eligibility does not depend on actual reclamation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

inductive Kind where
  | map | set | weakMap | weakSet
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.weak : Kind → Bool
  | .weakMap | .weakSet => true
  | _ => false

def Kind.paired : Kind → Bool
  | .map | .weakMap => true
  | _ => false

def Kind.label : Kind → String
  | .map => "Map" | .set => "Set" | .weakMap => "WeakMap" | .weakSet => "WeakSet"

def canonicalNumber (n : Number) : Number :=
  if n.isZero then .posZero else n

def canonical : Value → Value
  | .primitive (.number n) => .primitive (.number (canonicalNumber n))
  | v => v

abbrev Registered := SymbolId → Bool

def eligible (registered : Registered) : Value → Bool
  | .object _ => true
  | .symbol id => !registered id
  | _ => false

def allowed (registered : Registered) (kind : Kind) (key : Value) :=
  !kind.weak || eligible registered key

def keyFor (registered : Registered) (kind : Kind) (v : Value) : Option Value :=
  if allowed registered kind v then some (canonical v) else none

variable {a b : Value} {n m : Number} {registered : Registered} {kind : Kind}

theorem canonical_number_iff :
    canonicalNumber n = canonicalNumber m ↔ n.sameValueZero m = true := by
  rw [Number.sameValueZero_iff,← Number.isZero_iff,← Number.isZero_iff]
  constructor
  · intro h
    unfold canonicalNumber at h
    split at h
    next hn =>
      split at h
      next hm => exact .inr ⟨hn,hm⟩
      next hm => cases h;exact False.elim (hm rfl)
    next hn =>
      split at h
      next hm => cases h;exact False.elim (hn rfl)
      next hm => exact .inl h
  · rintro (rfl|⟨ha,hb⟩)
    · rfl
    rw [canonicalNumber,ite_eq_left ha,canonicalNumber,ite_eq_left hb]

theorem canonical_iff :
    canonical a = canonical b ↔ ArraySearch.equal .includes a b = true := by
  cases a with
  | object i | symbol i =>
    cases b with
    | primitive d => cases d <;> exact ⟨nofun,nofun⟩
    | _ => exact decide_eq_true_iff.symm
  | primitive d =>
    cases b with
    | object _ | symbol _ => cases d <;> exact ⟨nofun,nofun⟩
    | primitive e =>
      cases d <;> cases e <;> try exact decide_eq_true_iff.symm
      · exact ⟨fun eq => canonical_number_iff.mp (Datum.number.inj (Value.primitive.inj eq)),
          fun eq => congrArg (fun n => Value.primitive (.number n)) (canonical_number_iff.mpr eq)⟩

theorem canonical_idempotent (v : Value) : canonical (canonical v) = canonical v := by
  cases v with
  | primitive d =>
    cases d <;> try rfl
    simp only [canonical]
    unfold canonicalNumber
    split <;> rfl
  | _ => rfl

theorem eligible_iff : eligible registered a = true ↔
    (∃ i, a = .object i) ∨ (∃ i, a = .symbol i ∧ registered i = false) := by
  constructor
  · intro h
    cases a with
    | object i => exact .inl ⟨_,rfl⟩
    | symbol i =>
      refine .inr ⟨_,rfl,?_⟩
      rw [eligible] at h
      cases hit : registered i with
      | true => rw [hit] at h;cases h
      | false => rfl
    | _ => cases h
  · rintro (⟨_,rfl⟩|⟨_,rfl,no⟩)
    · rfl
    rw [eligible,no];rfl

theorem eligible_fixed (ok : eligible registered a = true) : canonical a = a := by
  rcases eligible_iff.mp ok with ⟨_,rfl⟩ | ⟨_,rfl,_⟩ <;> rfl

theorem weak_key (weak : kind.weak = true) :
    keyFor registered kind a = some b ↔ eligible registered a = true ∧ a = b := by
  rw [keyFor,allowed,weak]
  change (if eligible registered a then some (canonical a) else none) = _ ↔ _
  constructor
  · intro h
    split at h
    next ok => rw [eligible_fixed ok] at h;exact ⟨ok,Option.some.inj h⟩
    cases h
  · rintro ⟨ok,rfl⟩
    rw [ite_eq_left ok,eligible_fixed ok]

theorem strong_key (strong : kind.weak = false) (registered : Registered) (v : Value) :
    keyFor registered kind v = some (canonical v) := by
  rw [keyFor,allowed,strong];rfl

theorem zeros :
    canonical (.primitive (.number .negZero)) = .primitive (.number .posZero) ∧
    canonical (.primitive (.number .posZero)) = .primitive (.number .posZero) := ⟨rfl,rfl⟩

theorem object_identity {i j : ObjectId} :
    canonical (.object i) = canonical (.object j) ↔ i = j :=
  ⟨Value.object.inj,congrArg Value.object⟩

end JsProof.Objects.Keyed
