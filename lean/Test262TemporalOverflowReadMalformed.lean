import Test262TemporalOverflowReadParse

/-!
A known leading out-of-range component blocks every subsequent continuation, including all option reads.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)
open TemporalTypes (TypeErrorInfo Global Fault Caught Clean Stored)
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i d a : ObjectId}
variable {f : Family} {s : Text} {b : Bag} {p : Program} {x : Series} {v : ISO.Reading}
variable {keys : List Field} {events : List Event} {opt : Setup}

/-- A failed prefix with a range error in a complete two-digit field.
Missing parser coverage alone supplies no error certificate. -/
inductive Invalid : ISO.Goal → Text → Prop where
  | hour {s n t} : ISO.two s = some (n,58::t) → n ≥ 24 → Invalid .time s
  | short {s m t} : ISO.two s = some (m,45::t) → (m = 0 ∨ m > 12) → Invalid .monthDay s
  | month {s g y m t} : (g = .dateTime ∨ g = .zonedDateTime ∨ g = .yearMonth) →
      ISO.yearMonth s = some ((y,m),t) → (m = 0 ∨ m > 12) → Invalid g s

def invalid (g : ISO.Goal) (s : Text) : Bool :=
  if g = .time then
    match ISO.two s with
    | some (n,58::_) => decide (n ≥ 24)
    | _ => false
  else if g = .monthDay then
    match ISO.two s with
    | some (m,45::_) => decide (m = 0 ∨ m > 12)
    | _ => false
  else if g = .dateTime ∨ g = .zonedDateTime ∨ g = .yearMonth then
    match ISO.yearMonth s with
    | some ((_,m),_) => decide (m = 0 ∨ m > 12)
    | _ => false
  else false

theorem invalid_sound {g} (h : invalid g s = true) : Invalid g s := by
  unfold invalid at h
  split at h
  · subst g
    split at h
    · exact .hour (by assumption) (of_decide_eq_true h)
    · cases h
  split at h
  · subst g
    split at h
    · exact .short (by assumption) (of_decide_eq_true h)
    · cases h
  split at h
  · split at h
    · exact .month (by assumption) (by assumption) (of_decide_eq_true h)
    · cases h
  · cases h

def failed (f : Family) (s : Text) :=
  match ISO.target f with
  | some g => invalid g s && (ISO.fields g (s.takeWhile (· != 91))).isNone
  | none => false

structure Failed (f : Family) (s : Text) : Prop where
  component : ∃ g, ISO.target f = some g ∧ Invalid g s ∧ ISO.fields g (s.takeWhile (· != 91)) = none
  impossible : ∀ v, ¬ ISO.Parsed f s v
  before : ∀ {α : Type} (k : ISO.Reading → Option α), (ISO.convert f s).bind k = none

theorem failed_sound (h : failed f s = true) : Failed f s := by
  unfold failed at h
  split at h
  · rename_i g goal
    rw [Bool.and_eq_true] at h
    have no := Option.isNone_iff_eq_none.mp h.2
    have excluded : ∀ v, ¬ ISO.Parsed f s v := by
      intro v ok
      obtain ⟨z,_,_,_,target,_,fields,_⟩ := ok.input
      cases Option.some.inj (goal.symm.trans target)
      rw [no] at fields
      cases fields
    refine ⟨⟨g,goal,invalid_sound h.1,no⟩,excluded,?_⟩
    intro α k
    cases eq : ISO.convert f s with
    | none => rfl
    | some v => exact (excluded v (ISO.parsed eq)).elim
  · cases h

end JsProof.Test262.TemporalOverflowRead
