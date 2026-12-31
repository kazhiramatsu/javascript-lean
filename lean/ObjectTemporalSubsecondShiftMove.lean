import ObjectTemporalSubsecondShiftSpan

/-!
Fixed time with no date components. An epoch result uses closed instant bounds. A plain date-time uses the open civil bounds. A clock retains only the within-day remainder.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.SubsecondShift
open Values (Number Text)
open Rounding (orient Balanced balanced utc utc_exact checkedClock Civil)
open Resolution (Captured Saved field save)


def inside (n : Int) := decide (-limit - nsPerDay < n ∧ n < limit + nsPerDay)

def exceeds (n : Int) : Payload → Bool
  | .instant s | .zonedUTC s => !validInstant (s+n)
  | .dateTime d t => !inside (d.utc t+n)
  | _ => false

inductive Outside (n : Int) : Payload → Prop where
  | instant {s} : s+n < -limit ∨ limit < s+n → Outside n (.instant s)
  | zoned {s} : s+n < -limit ∨ limit < s+n → Outside n (.zonedUTC s)
  | civil {d : Date} {t} : d.utc t+n ≤ -limit - nsPerDay ∨ limit + nsPerDay ≤ d.utc t+n →
      Outside n (.dateTime d t)



theorem epoch_over {s : Int} (bad : (!validInstant s) = true) :
    s < -limit ∨ limit < s := by
  rw [validInstant,Bool.not_eq_true',decide_eq_false_iff_not] at bad
  by_cases lo : -limit ≤ s
  · exact .inr (Int.lt_of_not_ge fun hi => bad ⟨lo,hi⟩)
  · exact .inl (Int.lt_of_not_ge lo)

theorem outside {n x} (bad : exceeds n x = true) : Outside n x := by
  cases x <;> try cases bad
  case instant => exact .instant (epoch_over bad)
  case zonedUTC => exact .zoned (epoch_over bad)
  case dateTime d t =>
    rw [exceeds,inside,Bool.not_eq_true',decide_eq_false_iff_not] at bad
    by_cases lo : -limit - nsPerDay < d.utc t+n
    · exact .civil (.inr (Int.le_of_not_gt fun hi => bad ⟨lo,hi⟩))
    · exact .civil (.inl (Int.le_of_not_gt lo))

def move (n : Int) : Payload → Option Payload
  | .instant s => if validInstant (s+n) then some (.instant (s+n)) else none
  | .zonedUTC s => if validInstant (s+n) then some (.zonedUTC (s+n)) else none
  | .time t => (checkedClock (t.ns+n)).map Payload.time
  | .dateTime d t => (utc (d.utc t+n)).map (fun u => .dateTime u.date u.time)
  | _ => none

inductive Arrives (n : Int) : Payload → Payload → Prop where
  | instant {s} : validInstant (s+n) = true → Arrives n (.instant s) (.instant (s+n))
  | zoned {s} : validInstant (s+n) = true → Arrives n (.zonedUTC s) (.zonedUTC (s+n))
  | clock {s : Time} {t} : Balanced (s.ns+n) t → Arrives n (.time s) (.time t)
  | civil {d e : Date} {s t} : e.dateTime t = true → e.utc t = d.utc s+n →
      Arrives n (.dateTime d s) (.dateTime e t)

variable {n : Int} {x y : Payload}

theorem arrives (ok : move n x = some y) : Arrives n x y := by
  cases x <;> try cases ok
  case instant =>
    rw [move] at ok
    split at ok <;> cases ok
    exact .instant (by assumption)
  case zonedUTC =>
    rw [move] at ok
    split at ok <;> cases ok
    exact .zoned (by assumption)
  case time t =>
    rw [move] at ok
    cases h : checkedClock (t.ns+n) <;> rw [h] at ok <;> cases ok
    exact .clock (balanced h)
  case dateTime d t =>
    rw [move] at ok
    cases h : utc (d.utc t+n) <;> rw [h] at ok <;> cases ok
    exact .civil (utc_exact h).1 (utc_exact h).2

theorem Arrives.valid (h : Arrives n x y) : y.valid = true := by
  cases h with
  | clock proof => exact proof.valid
  | instant p | zoned p | civil p _ => exact p

theorem Arrives.family (h : Arrives n x y) : y.family = x.family := by cases h <;> rfl

theorem Arrives.within (h : Arrives n x y) : exceeds n x = false := by
  cases h with
  | clock => rfl
  | instant p | zoned p => simp only [exceeds,p,Bool.not_true]
  | civil p eq =>
    rw [exceeds,← eq]
    have ok := (Bool.and_eq_true_iff.mp p).2
    rw [inside,ok,Bool.not_true]

end JsProof.Objects.Temporal.SubsecondShift
