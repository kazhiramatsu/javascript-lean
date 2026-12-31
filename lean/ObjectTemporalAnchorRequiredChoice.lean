import ObjectTemporalRelativeTypeUnits
import ObjectTemporalRound

/-!
Normalize a single largestUnit or smallestUnit request for Duration.round. The default increment of one always passes validation. The reference-date guard has an exact converse, including for the string shorthand.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.AnchorRequired
open Values (Number Text)
open Options (Measure Field)
open RelativeType (largest larger calendar nonzero requiresDate)
open Observed (rank allowed)

inductive Form where
  | high
  | low (short : Bool)
  deriving Repr, Lean.ToExpr

def Form.key : Form → Field
  | .high => .largestUnit
  | .low _ => .smallestUnit

def Form.top (f : Form) (d : Duration) (u : Measure) : Measure :=
  match f with
  | .high => u
  | .low _ => larger (largest d) u

def Form.bottom (f : Form) (u : Measure) : Measure :=
  match f with
  | .high => .nanosecond
  | .low _ => u

theorem ordered (f : Form) (d : Duration) (u : Measure) :
    larger (f.top d u) (f.bottom u) = f.top d u := by
  suffices rank (f.top d u) ≤ rank (f.bottom u) from ite_eq_left this
  cases f with
  | high => change rank u ≤ rank .nanosecond; cases u <;> decide
  | low =>
    change rank (larger (largest d) u) ≤ rank u
    unfold larger
    split
    · assumption
    · exact Nat.le_refl _

theorem increment (u : Measure) (m : Nat) (hit : Observed.limit false u = some m) :
    allowed false 1 m = true := by
  cases u <;> cases hit <;> decide

/-- The omitted side of a one-key choice cannot invalidate the unit
    order or change whether a calendar reference is needed. -/
theorem required (f : Form) (d : Duration) (u : Measure) :
    (calendar (largest d) = true ∨ calendar (f.top d u) = true) ↔
      nonzero d ∨ calendar u = true := by
  rw [← Bool.or_eq_true,← RelativeType.needs]
  cases f with
  | high => rfl
  | low => exact RelativeType.smallest d u

structure Input where
  form : Form
  name : Text
  deriving Repr, Lean.ToExpr

def reject (d : Duration) (q : Input) : Bool :=
  (Options.unitName q.name).any (requiresDate d)

structure Failure (d : Duration) (q : Input) (u : Measure) : Prop where
  parsed : Options.unitName q.name = some u
  read : Options.read false q.name q.form.key = .next
  valid : Options.validate q.form.key q.name .all = .next
  order : larger (q.form.top d u) (q.form.bottom u) = q.form.top d u
  step : ∀ m, Observed.limit false (q.form.bottom u) = some m → allowed false 1 m = true
  guard : calendar (largest d) = true ∨ calendar (q.form.top d u) = true
  cause : nonzero d ∨ calendar u = true

theorem sameText {a b : Text} (hit : (a == b) = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | cases hit
  | cons u us ih =>
    cases b with
    | nil => cases hit
    | cons v vs =>
      change List.beq (u :: us) (v :: vs) = true at hit
      rw [List.beq_cons_cons,Bool.and_eq_true] at hit
      rw [Nat.eq_of_beq_eq_true hit.1,ih hit.2]

theorem exact_guard (d : Duration) (q : Input) :
    reject d q = true ↔ ∃ u, Failure d q u := by
  constructor
  · intro ok
    unfold reject at ok
    cases hp : Options.unitName q.name with
    | none => rw [hp] at ok; cases ok
    | some u =>
      rw [hp] at ok
      have cause := (RelativeType.needs d u).mp ok
      refine ⟨u,hp,?_,?_,ordered ..,increment (q.form.bottom u),(required q.form d u).mpr cause,cause⟩
      · cases q.form <;> simp [Form.key,Options.read,hp,Options.accept]
      · have diff : (q.name == Options.ascii "auto") = false := by
          cases h : q.name == Options.ascii "auto" with
          | false => rfl
          | true =>
            rw [sameText h] at hp
            have absent : Options.unitName (Options.ascii "auto") = none := by decide
            rw [absent] at hp
            cases hp
        rw [Options.validate,diff,ite_eq_right Bool.false_ne_true,hp]
        rfl
  · rintro ⟨u,event⟩
    rw [reject,event.parsed]
    exact (RelativeType.needs d u).mpr event.cause

end JsProof.Objects.Temporal.AnchorRequired
