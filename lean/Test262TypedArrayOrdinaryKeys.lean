import Test262TypedArrayOrdinaryTrace

/-! Validate each key before projecting the ordinary part of the
receiver. Neither unsupported numeric text nor a canonical index can
be mistaken for a fresh named property. Reusing the local frame after
a callback requires both externally accessible prototypes to match. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayOrdinary
open Objects TypedArrayIndex
open Values (Text)

def allowed (k : Key) := available k && decide (route k = some .ordinary)

def permits (arg : Text) : Action → Bool
  | .detach => true
  | .property _ ref _ _ => allowed (ref.get arg)

def legal (arg : Text) : Action → Prop
  | .detach => True
  | .property _ ref _ _ => available (ref.get arg) = true ∧ Classified (ref.get arg) .ordinary

theorem allowed_iff : allowed k = true ↔ available k = true ∧ Classified k .ordinary := by
  rw [allowed,Bool.and_eq_true,decide_eq_true_iff,classified_iff]

theorem admitted_iff {actions : List Action} : actions.all (permits arg) = true ↔ ∀ a ∈ actions, legal arg a := by
  rw [Values.checked_all]
  constructor
  · intro yes a hit
    have ok := yes a hit
    cases a with
    | detach => trivial
    | property => exact allowed_iff.mp ok
  · intro yes a hit
    have ok := yes a hit
    cases a with
    | detach => rfl
    | property => exact allowed_iff.mpr ok

theorem numeric_excluded (yes : allowed k = true) (tag : Classified k (.numeric n)) : False := by
  cases ((allowed_iff.mp yes).2.unique tag)

theorem no_negative_zero : allowed (.string minusZero) = false := rfl

structure Callback (h : Store) (actions : List Action) (off : Bool) (arg : Text) : Prop where
  legalKeys : ∀ a ∈ actions, legal arg a
  trace : ∃ t, Steps arg h actions t ∧ t.extra.detached = off ∧
    t.node 1 = h.node 1 ∧ t.node 2 = h.node 2

def once (h : Store) (actions : List Action) (off : Bool) (arg : Text) : Bool :=
  actions.all (permits arg) &&
    match run arg h actions with
    | none => false
    | some t => decide (t.extra.detached = off ∧ t.node 1 = h.node 1 ∧ t.node 2 = h.node 2)

theorem callback_iff : once h actions off arg = true ↔ Callback h actions off arg := by
  rw [once,Bool.and_eq_true,admitted_iff]
  constructor
  · rintro ⟨legalKeys,ok⟩
    cases done : run arg h actions with
    | none => rw [done] at ok;cases ok
    | some t =>
      rw [done] at ok
      exact ⟨legalKeys,t,steps_iff.mp done,of_decide_eq_true ok⟩
  · rintro ⟨valid,t,done,rest⟩
    rw [steps_iff.mpr done]
    exact ⟨valid,decide_eq_true rest⟩

end JsProof.Test262.TypedArrayOrdinary
