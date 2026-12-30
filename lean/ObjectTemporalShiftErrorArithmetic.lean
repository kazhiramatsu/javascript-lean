import ObjectTemporalAddResult

/-!
Separate the balanced month index from day regulation. For PlainDateTime the quotient is a floor, including a borrow from before midnight. The adjusted Date Duration Record must still pass IsValidDuration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.ShiftError
open Values (Number Text)
open Rounding (Civil orient)
open Constrain (count)
variable {v : Payload} {date : Date} {time : Time} {d : Duration} {sub reject : Bool}
variable {ns : Int} {a : Civil}

/-- CalendarDateAdd checks the old day before the week and day displacement. -/
def unregulated (a : Civil) (sub : Bool) (d : Duration) : Date :=
  let i := a.index + count sub d
  ⟨i / 12,(i % 12).toNat + 1,a.date.day⟩

structure InvalidDay (a : Civil) (sub : Bool) (d : Duration) : Prop where
  index : (unregulated a sub d).year * 12 + (unregulated a sub d).month - 1 =
    a.index + count sub d
  day : (unregulated a sub d).day = a.date.day
  invalid : (unregulated a sub d).valid = false

theorem balanced (h : (unregulated a sub d).valid = false) : InvalidDay a sub d := by
  refine ⟨?_,rfl,h⟩
  dsimp only [unregulated]
  generalize a.index + count sub d = i
  rw [Int.natCast_add,Int.toNat_of_nonneg (Int.emod_nonneg i (by decide : (12 : Int) ≠ 0))]
  change i / 12 * 12 + (i % 12 + 1) - 1 = i
  rw [← Int.add_assoc,Int.add_sub_cancel,Int.mul_comm,Int.add_comm]
  exact Int.emod_add_mul_ediv i 12

def whole (time : Time) (sub : Bool) (d : Duration) : Int :=
  time.ns + orient sub d.normalized

def adjusted (time : Time) (sub : Bool) (d : Duration) : Duration :=
  {years := orient sub d.years, months := orient sub d.months, weeks := orient sub d.weeks,
    days := whole time sub d / nsPerDay}

structure Carry (time : Time) (sub : Bool) (d : Duration) : Prop where
  clock : ∃ remainder, 0 ≤ remainder ∧ remainder < nsPerDay ∧
    remainder + nsPerDay * (adjusted time sub d).days = whole time sub d
  invalid : (adjusted time sub d).valid = false

theorem carry (h : (adjusted time sub d).valid = false) : Carry time sub d := by
  have positive : 0 < nsPerDay := by decide
  exact ⟨⟨_,Int.emod_nonneg _ (Int.ne_of_gt positive),
    Int.emod_lt_of_pos _ positive,Int.emod_add_mul_ediv _ _⟩,h⟩

def firstDay (date : Date) := {date with day := 1}

def noDate (d : Duration) : Prop :=
  d.years = 0 ∧ d.months = 0 ∧ d.weeks = 0 ∧ d.days = 0

instance (d : Duration) : Decidable (noDate d) := by unfold noDate; infer_instance

def smallUnits (d : Duration) : Prop :=
  d.weeks ≠ 0 ∨ d.days ≠ 0 ∨ d.normalized - d.days * nsPerDay ≠ 0

instance (d : Duration) : Decidable (smallUnits d) := by unfold smallUnits; infer_instance

end JsProof.Objects.Temporal.ShiftError
