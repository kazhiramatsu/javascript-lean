import Test262TemporalInlineOptionsCompute

/-!
Characterize equality in both directions without converting a nanosecond
count to a floating-point number. The comparison is used only for inputs
whose records have no calendar-relative units.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)

variable {s : Subject} {a : Arguments} {o : Outcome} {b : Bag} {f : Family}
variable {p : Program} {z : Row} {x : Input} {v : Payload} {h : Bool}
variable {S : Type} {r : Realm} {w t u : World S} {i j n : ObjectId}

structure Fixed (xs : Bag) : Prop where
  valid : validDuration xs false
  calendar : let d := TemporalTypes.duration xs
             d.years = 0 ∧ d.months = 0 ∧ d.weeks = 0

theorem fixed (ok : span b) : Fixed b := by
  rw [span] at ok
  dsimp only at ok
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,ok.2⟩

inductive Ordered (x y : Int) : Int → Prop where
  | before : x < y → Ordered x y (-1)
  | same : x = y → Ordered x y 0
  | after : y < x → Ordered x y 1

abbrev ticks (xs : Bag) := (TemporalTypes.duration xs).normalized

theorem ordered (a b : Bag) : Ordered (ticks a) (ticks b) (orderOf a b) := by
  unfold orderOf
  dsimp only
  split
  · exact .before (by assumption)
  · rename_i le
    split
    · exact .after (by assumption)
    · rename_i ge
      exact .same (Int.le_antisymm (Int.not_lt.mp ge) (Int.not_lt.mp le))

theorem equal_iff (a b : Bag) : orderOf a b = 0 ↔ ticks a = ticks b := by
  constructor
  · intro eq
    have outcome := ordered a b
    rw [eq] at outcome
    cases outcome with
    | same ok => exact ok
  · intro eq
    unfold orderOf
    dsimp only
    change ticks a = ticks b at eq
    change (if ticks a < ticks b then _ else if ticks b < ticks a then _ else _) = _
    rw [eq,ite_eq_right (Int.lt_irrefl _),ite_eq_right (Int.lt_irrefl _)]

end JsProof.Test262.TemporalInlineOptions
