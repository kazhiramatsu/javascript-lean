import ObjectTemporalRoundWindow
import ObjectTemporalConstrainShift

/-!
Calendar arithmetic in ISO and UTC. Balance years and months, constrain
the original day, then move by weeks and the signed remainder. PlainDate
discards incomplete days toward zero. YearMonth excludes time and days.
A zoned path also checks the intermediate instant before the time offset.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Add
open Rounding (Civil orient utc Shift)
open Constrain (Returned finish count)

def usable : Family → Duration → Bool
  | .date,_ | .dateTime,_ | .zonedDateTime,_ => true
  | .yearMonth,d => Constrain.calendarOnly d
  | _,_ => false

def nanos (f : Family) (d : Duration) :=
  if f = .date then d.normalized.tdiv nsPerDay * nsPerDay else d.normalized

def elapsed (f : Family) (sub : Bool) (d : Duration) :=
  orient sub (d.weeks * 7 * nsPerDay + nanos f d)

def daysOnly (sub : Bool) (d : Duration) :=
  orient sub ((d.weeks * 7 + d.days) * nsPerDay)

def inside (f : Family) (a : Civil) (sub : Bool) (d : Duration) : Bool :=
  if f = .zonedDateTime then
    validInstant a.epoch && validInstant (a.epoch + daysOnly sub d)
  else true

structure Record (f : Family) (a : Civil) (sub : Bool) (d : Duration)
    (b t : Civil) : Prop where
  calendar : Shift a 1 (count sub d) b
  range : inside f b sub d = true
  target : t.date.dateTime t.time = true
  time : t.epoch = b.epoch + elapsed f sub d

def advance (f : Family) (sub : Bool) (d : Duration) (a : Civil) : Option Civil := do
  let n := count sub d
  guard (Rounding.suitable a 1 n)
  let b := a.shift 1 n
  guard (inside f b sub d)
  utc (b.epoch + elapsed f sub d)

variable {f : Family} {a b t : Civil} {sub : Bool} {d : Duration}

theorem record (h : advance f sub d a = some t) : ∃ b, Record f a sub d b t := by
  unfold advance at h
  dsimp only at h
  cases valid : Rounding.suitable a 1 (count sub d) <;> rw [valid] at h
  · cases h
  cases range : inside f (a.shift 1 (count sub d)) sub d <;> rw [range] at h
  · cases h
  have done := Rounding.utc_exact (t := t)
    (ns := (a.shift 1 (count sub d)).epoch + elapsed f sub d) h
  exact ⟨_,Rounding.suitable_shift valid,range,done.1,done.2⟩

theorem Record.month (h : Record f a sub d b t) :
    b.index - a.index = count sub d := Constrain.difference h.calendar

theorem Record.clamp (h : Record f a sub d b t) :
    b.date.day = min a.date.day (days b.date.year b.date.month) ∧ b.time = a.time :=
  Constrain.constrained_day h.calendar

theorem Record.rest (h : Record f a sub d b t) :
    t.epoch - b.epoch = elapsed f sub d := by
  rw [h.time,Int.add_comm,Int.add_sub_cancel]

theorem inverse (f : Family) (d : Duration) :
    elapsed f false d + elapsed f true d = 0 := by
  rw [Int.add_comm]
  exact Int.add_left_neg _

end JsProof.Objects.Temporal.Add
