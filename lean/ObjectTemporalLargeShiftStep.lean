import ObjectTemporalLargeShiftDays

/-!
Prove the conversion to a signed date duration before attributing the
RangeError to CalendarDateAdd. The date-time path checks the adjusted
date duration and year-month starts from the first day of the month.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.LargeShift
open Values (Number Text)
open Rounding (Civil)
open Constrain (count)
variable {a b : Civil} {d : Duration} {day : Int} {v : Payload}

def usable (v : Payload) (d : Duration) : Bool :=
  match v with
  | .date _ => decide (d.normalized.tdiv nsPerDay = d.days)
  | .dateTime _ t => decide (ShiftError.adjusted t false d = d)
  | .yearMonth _ => Constrain.calendarOnly d
  | _ => false

def check (v : Payload) (d : Duration) :=
  d.valid && usable v d && (Rounding.civil v).any fun a =>
    a.date.date && calendar a d

inductive Prepared (d : Duration) : Payload → Prop where
  | date {x} : d.normalized.tdiv nsPerDay = d.days → Prepared d (.date x)
  | clock {x t} : ShiftError.adjusted t false d = d →
      (ShiftError.adjusted t false d).valid = true → Prepared d (.dateTime x t)
  | month {x} : Constrain.calendarOnly d = true → (ShiftError.firstDay x).date = true →
      Prepared d (.yearMonth x)

structure Failed (v : Payload) (d : Duration) : Prop where
  valid : d.valid = true
  input : Prepared d v
  shift : ∃ a, Rounding.civil v = some a ∧ a.date.date = true ∧ Outside a d

theorem failed (h : check v d = true) : Failed v d := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨valid,ok⟩,data⟩ := h
  cases start : Rounding.civil v <;> rw [start] at data
  · cases data
  rw [Option.any_some,Bool.and_eq_true] at data
  refine ⟨valid,?_,_,start,data.1,outside data.2⟩
  cases v with
  | date => exact .date (of_decide_eq_true ok)
  | dateTime x t =>
    have same : ShiftError.adjusted t false d = d := of_decide_eq_true ok
    exact .clock same (same.symm ▸ valid)
  | yearMonth =>
    cases start
    exact .month ok data.1
  | _ => cases ok

end JsProof.Objects.Temporal.LargeShift
