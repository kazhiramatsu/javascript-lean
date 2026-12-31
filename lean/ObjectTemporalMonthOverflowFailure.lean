import ObjectTemporalMonthOverflowLimit

/-!
PlainDate truncates the time duration to whole days. PlainDateTime adds the current clock before taking the floor, including negative values. PlainYearMonth tests the units before constructing its first day.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthOverflow
open Values (Number Text)

open ShiftError (adjusted whole)
variable {d : Duration} {v : Payload}

/-- Truncation toward zero when the receiver has no time of day. -/
def withoutTime (d : Duration) : Duration :=
  {years := d.years,months := d.months,weeks := d.weeks,days := d.normalized.tdiv nsPerDay}

def fails (d : Duration) : Payload → Bool
  | .date date => overflow date (withoutTime d)
  | .dateTime date time =>
    let r := adjusted time false d
    !r.valid || overflow date r
  | .yearMonth date => ShiftError.fails false false d (.yearMonth date)
  | _ => false

/-- Failures in the default constrain branch. For YearMonth the weeks
    restriction and the intermediate first-of-month check are distinct. -/
inductive Fails (d : Duration) : Payload → Prop where
  | plain {date : Date} : PastEnd date (withoutTime d) → Fails d (.date date)
  | clock {date : Date} {time : Time} : ShiftError.Carry time false d →
      Fails d (.dateTime date time)
  | dateTime {date : Date} {time : Time} {ns : Int} :
      0 ≤ ns → ns < nsPerDay →
      ns + nsPerDay * (adjusted time false d).days = whole time false d →
      PastEnd date (adjusted time false d) → Fails d (.dateTime date time)
  | month {date : Date} : ShiftError.Fails false false d (.yearMonth date) →
      Fails d (.yearMonth date)

theorem failed (ok : fails d v = true) : Fails d v := by
  cases v <;> try solve | cases ok
  case date date => exact .plain (past ok)
  case yearMonth date => exact .month (ShiftError.failed ok)
  case dateTime date tm =>
    have positive : 0 < nsPerDay := by decide
    rw [fails] at ok
    dsimp only at ok
    cases early : (adjusted tm false d).valid with
    | false => exact .clock (ShiftError.carry early)
    | true =>
      rw [early] at ok
      exact .dateTime (Int.emod_nonneg _ (Int.ne_of_gt positive))
        (Int.emod_lt_of_pos _ positive) (Int.emod_add_mul_ediv _ _) (past ok)

end JsProof.Objects.Temporal.MonthOverflow
