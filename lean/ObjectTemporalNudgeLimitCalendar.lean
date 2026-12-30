import ObjectTemporalExactDate
import ObjectTemporalIncrement

/-!
Compute the ISO difference before rounding. An exact positive number of
calendar months leaves no residual days or time. PlainYearMonth retains
the year component. The other two families use month as largest unit.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.NudgeLimit
open Values (Number Text)
open Rounding (Civil Mode signed Difference)
open Options (Measure)
variable {a b t : Civil} {q k : Int} {f : Family} {x y : Payload}

def largest (f : Family) : Measure :=
  if f = .yearMonth then .year else .month

def years (f : Family) (q : Int) := if largest f = .year then q.tdiv 12 else 0
def months (f : Family) (q : Int) := q - years f q * 12

def record (f : Family) (q m : Int) : Duration :=
  { years := years f q, months := m }

theorem total (f : Family) (q : Int) : years f q * 12 + months f q = q := by
  rw [months,Int.add_comm,Int.sub_add_cancel]

def aligned (f : Family) (a b t : Civil) (q : Int) :=
  a.date.date && b.date.date && Exact.good a b t q &&
  decide (a.epoch < b.epoch ∧ 0 < q ∧ (a.months q).date = b.date ∧
    (a.months q).time = b.time ∧ 0 ≤ months f q) && (record f q (months f q)).valid

structure Whole (f : Family) (a b : Civil) (q : Int) : Prop where
  dates : a.date.date = true ∧ b.date.date = true
  boundaries : ∃ t, Exact.Split a b t q
  later : a.epoch < b.epoch
  sign : 0 < q
  date : (a.months q).date = b.date
  clock : (a.months q).time = b.time
  nonnegative : 0 ≤ months f q
  pieces : years f q * 12 + months f q = q
  valid : (record f q (months f q)).valid = true

theorem whole (origin : Exact.adjust a b = some t) (yes : aligned f a b t q = true) :
    Whole f a b q := by
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨one,two⟩,interval⟩,later,sign,date,clock,positive⟩,valid⟩ := yes
  exact ⟨⟨one,two⟩,⟨t,Exact.split origin interval⟩,later,sign,date,clock,positive,total f q,valid⟩

end JsProof.Objects.Temporal.NudgeLimit
