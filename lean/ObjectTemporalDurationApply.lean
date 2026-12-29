import ObjectTemporalDurationTime

/-!
Successful arithmetic with a parsed duration. Instant needs a pure
time span. PlainTime wraps within a day. The civil projection handles
the ISO calendar and UTC, including subtraction before the epoch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DurationTime
open Rounding (orient checkedClock Balanced)

def shift (v : Payload) (sub : Bool) (d : Duration) : Option Payload :=
  match v with
  | .duration a => (sum a sub d).map Payload.duration
  | .instant n =>
    let z := n + orient sub d.normalized
    if fixed d && decide (d.days = 0) && validInstant z then some (.instant z) else none
  | .time t =>
    if fixed d then (checkedClock (t.ns + orient sub d.normalized)).map Payload.time else none
  | _ => Add.compute v sub d

inductive Shift (sub : Bool) (d : Duration) : Payload → Payload → Prop where
  | duration {a b} : Sum a sub d b → Shift sub d (.duration a) (.duration b)
  | instant {n z} : fixed d = true → d.days = 0 → validInstant z = true →
      z - n = orient sub d.normalized → Shift sub d (.instant n) (.instant z)
  | time {s : Time} {t} : fixed d = true → Balanced (s.ns + orient sub d.normalized) t →
      Shift sub d (.time s) (.time t)
  | civil {v y} : Add.Added v sub d y → Shift sub d v y

variable {a b : Payload} {sub : Bool} {d : Duration}

theorem shifted (h : shift a sub d = some b) : Shift sub d a b := by
  cases a <;> try exact .civil (Add.computed h)
  case instant n =>
    rw [shift] at h
    dsimp only at h
    split at h
    · next good =>
      cases h
      rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at good
      exact .instant good.1.1 good.1.2 good.2 (by rw [Int.add_comm,Int.add_sub_cancel])
    · cases h
  case time t =>
    rw [shift] at h
    split at h
    · next noCalendar =>
      cases step : checkedClock (t.ns + orient sub d.normalized) with
      | none => rw [step] at h; cases h
      | some result =>
        rw [step] at h
        cases h
        exact .time noCalendar (Rounding.balanced step)
    · cases h
  case duration x =>
    rw [shift] at h
    cases step : sum x sub d with
    | none => rw [step] at h; cases h
    | some result =>
      rw [step] at h
      cases h
      exact .duration (summed step)

theorem Shift.family (h : Shift sub d a b) : b.family = a.family := by
  cases h with
  | civil proof => exact proof.family
  | _ => rfl

theorem Shift.valid (h : Shift sub d a b) : b.valid = true := by
  cases h with
  | duration proof => exact proof.valid
  | instant _ _ ok _ => exact ok
  | time _ proof => exact proof.valid
  | civil proof => exact proof.valid

end JsProof.Objects.Temporal.DurationTime
