import ObjectTemporalRoundDuration

/-!
ISO date differences with an explicit largest unit. First correct
the end date if its time of day points in the opposite direction to
the full interval. Count year and month candidates with the original
day of month. Constrain the day only after selecting the month.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Exact
open Rounding (Civil orient toward)
open Options (Measure)

def clockDelta (a b : Civil) : Int := (b.time.ns : Int) - a.time.ns

def correction (a b : Civil) : Int :=
  if a.epoch < b.epoch ∧ clockDelta a b < 0 then -1
  else if b.epoch < a.epoch ∧ 0 < clockDelta a b then 1
  else 0

def adjust (a b : Civil) := Rounding.utc (b.epoch + correction a b * nsPerDay)

structure Adjusted (a b t : Civil) : Prop where
  valid : t.date.dateTime t.time = true
  sameClock : t.time.ns = b.time.ns
  day : t.date.epochDays = b.date.epochDays + correction a b
  exact : t.epoch = b.epoch + correction a b * nsPerDay

def later (back : Bool) (i j : Int) := if back then decide (i < j) else decide (j < i)

def past (back : Bool) (a t : Civil) (n : Int) :=
  let index := a.index + n
  later back index t.index ||
    (decide (index = t.index) && later back a.date.day t.date.day)

def candidate (back : Bool) (a t : Civil) : Int :=
  let raw := t.index - a.index
  if past back a t raw then raw - orient back 1 else raw

def edge (back : Bool) (a t : Civil) (n width : Int) :=
  decide (0 ≤ orient back n) && !past back a t n &&
    past back a t (n + orient back width)

structure Boundary (back : Bool) (a t : Civil) (n width : Int) : Prop where
  sign : 0 ≤ orient back n
  allowed : past back a t n = false
  next : past back a t (n + orient back width) = true

theorem boundary {back : Bool} {a t : Civil} {n width : Int}
    (ok : edge back a t n width = true) : Boundary back a t n width := by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

structure Split (a b t : Civil) (n : Int) : Prop where
  adjusted : Adjusted a b t
  years : Boundary (toward a b) a t (n.tdiv 12 * 12) 12
  months : Boundary (toward a b) a t n 1
  exact : n.tdiv 12 * 12 + n.tmod 12 = n
  anchor : Rounding.Shift a 1 n (a.months n)

def good (a b t : Civil) (n : Int) :=
  decide (t.time.ns = b.time.ns ∧ t.date.epochDays = b.date.epochDays + correction a b) &&
    edge (toward a b) a t (n.tdiv 12 * 12) 12 && edge (toward a b) a t n 1 &&
    Rounding.suitable a 1 n

theorem split {a b t : Civil} {n : Int}
    (adj : adjust a b = some t) (ok : good a b t n = true) : Split a b t n := by
  obtain ⟨valid,epoch⟩ := Rounding.utc_exact adj
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨clock,date⟩,year⟩,month⟩,possible⟩ := ok
  have anchor := Rounding.suitable_shift possible
  rw [Rounding.Civil.shift,Int.one_mul] at anchor
  refine ⟨⟨valid,clock,date,epoch⟩,boundary year,boundary month,?_,anchor⟩
  rw [Int.add_comm,Int.mul_comm,Int.tmod_add_mul_tdiv]

end JsProof.Objects.Temporal.Exact
