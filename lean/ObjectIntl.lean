import ObjectModel

/-!
ECMA-402 (2026) §§10–19, entry through RequireInternalSlot. The slot
belongs to the receiver identity. No property lookup, forwarding or
coercion participates. Operations that first apply the legacy unwrap
algorithm require a separate entry rule.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Intl

abbrev Slots := ObjectId → String → Bool

def initialized (slots : Slots) (family : String) : Value → Bool
  | .object i => slots i family
  | _ => false

variable {S A : Type}

def enter (slots : Slots) (family : String) (self : Value) (args : List Value) (h : Heap S)
    (next : ObjectId → List Value → Heap S → Option (Outcome S A)) :
    Option (Outcome S A) :=
  match self with
  | .object i => if slots i family then next i args h else some (.typeError,h)
  | _ => some (.typeError,h)

/-- Quantifying over every continuation distinguishes rejection by the
    receiver check from a later TypeError in argument conversion. -/
def Rejects (slots : Slots) (family : String) (self : Value) (args : List Value)
    (h : Heap S) : Prop :=
  ∀ (A : Type) (k : ObjectId → List Value → Heap S → Option (Outcome S A)),
    enter slots family self args h k = some (.typeError,h)

variable {slots : Slots} {family : String} {v : Value} {args : List Value} {h : Heap S}

theorem reject (bad : initialized slots family v = false) :
    Rejects slots family v args h := by
  intro A k
  cases v with
  | object i =>
    change slots i family = false at bad
    rw [enter,bad]; rfl
  | _ => rfl

theorem accepts {i : ObjectId} (valid : slots i family = true)
    (k : ObjectId → List Value → Heap S → Option (Outcome S A)) :
    enter slots family (.object i) args h k = k i args h := by
  rw [enter,valid]; rfl

theorem rejects_iff :
    Rejects slots family v args h ↔ initialized slots family v = false := by
  refine ⟨?_,reject⟩
  intro denied
  cases v with
  | object i =>
    cases ok : slots i family with
    | false => exact ok
    | true =>
      have test := denied Unit (fun _ _ _ => none)
      rw [accepts ok] at test
      cases test
  | _ => rfl

/-- A prototype or Proxy target can carry the slot without passing
    the slot to the object referencing it. -/
theorem separate {i target : ObjectId} (valid : slots target family = true)
    (blank : slots i family = false) (args : List Value) (h : Heap S) :
    i ≠ target ∧ Rejects slots family (.object i) args h ∧
      ¬Rejects slots family (.object target) args h := by
  refine ⟨fun eq => ?_,reject blank,fun bad => ?_⟩
  · subst i; rw [valid] at blank; cases blank
  · have mismatch : slots target family = false := rejects_iff.mp bad
    rw [valid] at mismatch
    cases mismatch

end JsProof.Objects.Intl
