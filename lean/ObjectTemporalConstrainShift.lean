import ObjectTemporalConstrainCivil

/-!
Adding and subtracting durations made up solely of years and months.
Balance the year and month together before taking the last available
day. This distinguishes a field update such as month 13 from an
addition of one month to December. UTC has a fixed offset.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Constrain
open Rounding (Civil)
open Values (Number Text)

open Rounding (civil suitable Shift)

def calendarOnly (d : Duration) :=
  decide (d.weeks = 0 ∧ d.days = 0 ∧ d.hours = 0 ∧ d.minutes = 0 ∧ d.seconds = 0 ∧
    d.milliseconds = 0 ∧ d.microseconds = 0 ∧ d.nanoseconds = 0)

def count (sub : Bool) (d : Duration) : Int :=
  let n := d.years * 12 + d.months
  if sub then -n else n

def move (v : Payload) (sub : Bool) (d : Duration) : Option Payload := do
  guard (d.valid && calendarOnly d)
  let a ← civil v
  guard (a.date.date && suitable a 1 (count sub d))
  let b := a.shift 1 (count sub d)
  guard b.date.date
  finish v.family b

structure Moved (v : Payload) (sub : Bool) (d : Duration) (result : Payload) : Prop where
  duration : d.valid = true
  units : calendarOnly d = true
  changed : ∃ a b : Civil, civil v = some a ∧ a.date.date = true ∧
    Shift a 1 (count sub d) b ∧ b.date.date = true ∧ Returned v.family b result

variable {sub : Bool} {d : Duration} {v result : Payload} {a b : Civil}

theorem moved (h : move v sub d = some result) : Moved v sub d result := by
  unfold move at h
  obtain ⟨_,valid,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨a,start,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,ok,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,endDate,h⟩ := Assign.bind_some_iff.mp h
  unfold guard at valid ok endDate
  split at valid <;> try cases valid
  split at ok <;> try cases ok
  split at endDate <;> try cases endDate
  rename_i units fits stop
  rw [Bool.and_eq_true] at units fits
  exact ⟨units.1,units.2,a,_,start,fits.1,Rounding.suitable_shift fits.2,stop,
    returned_iff.mp h⟩

theorem constrained_day (h : Shift a 1 (count sub d) b) :
    b.date.day = min a.date.day (days b.date.year b.date.month) ∧ b.time = a.time := by
  rw [h.add]
  exact ⟨rfl,rfl⟩

theorem difference (h : Shift a 1 (count sub d) b) :
    b.index - a.index = count sub d := by
  rw [h.index,Int.one_mul,Int.add_comm,Int.add_sub_cancel]

theorem shorter (h : Shift a 1 (count sub d) b)
    (short : days b.date.year b.date.month < a.date.day) :
    b.date.day = days b.date.year b.date.month :=
  (constrained_day h).1.trans (Nat.min_eq_right (Nat.le_of_lt short))

end JsProof.Objects.Temporal.Constrain
