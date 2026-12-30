import Test262TemporalZonedEventsRound

/-!
The UTC offset is constant. A change at any instant in either
direction is impossible. Comparisons use epoch nanoseconds, while
equality here also relies on both inputs being in the same UTC
zone and the same ISO calendar.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonedEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalFieldEvents (Fresh)
open TemporalDisplayEvents (reads)
open Rounding (interval signed Difference)
open Precision (Settings Fields)
open Options (Measure)

open TemporalFieldEvents (computed Resolved resolved accesses)

def transition (offset : Int → Int) (x t : Int) (forward : Bool) :=
  (if forward then x < t else t < x) ∧ offset (t-1) ≠ offset t

def utcOffset (_ : Int) : Int := 0

theorem fixed_offset (k x t : Int) (forward : Bool) :
    ¬transition (fun _ => k) x t forward :=
  fun h => h.2 rfl

def direction (b : Bag) : Option Bool := do
  let .text s := b.fetch (ascii "direction") | none
  if s = ascii "next" then return true
  if s = ascii "previous" then return false
  none

def order (x y : Int) : Int :=
  if x < y then -1 else if y < x then 1 else 0

theorem compared (x y : Int) :
    (x < y ∧ order x y = -1) ∨ (x = y ∧ order x y = 0) ∨ (y < x ∧ order x y = 1) := by
  unfold order
  split
  · exact .inl ⟨by assumption,rfl⟩
  · rename_i h
    split
    · exact .inr (.inr ⟨by assumption,rfl⟩)
    · rename_i g
      exact .inr (.inl ⟨Int.le_antisymm (Int.le_of_not_gt g) (Int.le_of_not_gt h),rfl⟩)

def other (b : Bag) : Option Int := do
  let .zonedUTC n ← computed .zonedDateTime false b | none
  return n

theorem supplied {b n} (ok : other b = some n) : Resolved .zonedDateTime false b (.zonedUTC n) := by
  obtain ⟨v,calcValue,h⟩ := Exact.next ok
  cases v <;> cases h
  exact resolved calcValue

def fields := accesses .zonedDateTime false

def roundSteps := reads (Options.roundTime .dayTime)

theorem orderOfOptions :
    Options.readOrder .round .zonedDateTime = some (Options.roundTime .dayTime) := rfl

def transitionSteps : Steps := [(ascii "direction",.text)]

def Seen (b : Bag) (ks : Steps) (log : Events) :=
  Reads b ks (results b ks) log

def trace (b : Bag) (ks : Steps) (log : Events) :=
  verify b ks && checkLog (events b ks) log

theorem seen {b ks log} (h : trace b ks log = true) : Seen b ks log := by
  rw [trace,Bool.and_eq_true] at h
  rw [← log_eq h.2]
  exact TemporalBagEvents.verifiedReads h.1

end JsProof.Test262.TemporalZonedEvents
