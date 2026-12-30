import ObjectTemporalShiftErrorArithmetic

/-!
Identify an actual exception step. An unsupported operation never counts as rejection. The UTC fast path checks only the instant. A calendar displacement must instead start from an exact civil rendering of the receiver.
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

inductive Fails (sub reject : Bool) (d : Duration) : Payload → Prop where
  | date {date : Date} : reject = true →
      InvalidDay ⟨date,{}⟩ sub d → Fails sub reject d (.date date)
  | clock {date : Date} {time : Time} : Carry time sub d → Fails sub reject d (.dateTime date time)
  | units {date : Date} : smallUnits d → Fails sub reject d (.yearMonth date)
  | first {date : Date} : ¬ smallUnits d → (firstDay date).date = false →
      Fails sub reject d (.yearMonth date)
  | instant {ns : Int} : noDate d → validInstant (ns + orient sub d.normalized) = false →
      Fails sub reject d (.zonedUTC ns)
  | calendar {ns : Int} {a : Civil} : ¬ noDate d → reject = true → Rounding.utc ns = some a → a.epoch = ns →
      a.date.dateTime a.time = true → InvalidDay a sub d → Fails sub reject d (.zonedUTC ns)

def fails (sub reject : Bool) (d : Duration) : Payload → Bool
  | .date date => reject && !(unregulated ⟨date,{}⟩ sub d).valid
  | .dateTime _ time => !(adjusted time sub d).valid
  | .yearMonth date => if smallUnits d then true else !(firstDay date).date
  | .zonedUTC ns =>
    if noDate d then !(validInstant (ns + orient sub d.normalized))
    else match Rounding.utc ns with
      | some a => reject && !(unregulated a sub d).valid
      | none => false
  | _ => false

theorem failed (ok : fails sub reject d v = true) : Fails sub reject d v := by
  cases v with
  | date date =>
    rw [fails,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact .date ok.1 (balanced ok.2)
  | dateTime date time =>
    rw [fails,Bool.not_eq_true'] at ok
    exact .clock (carry ok)
  | yearMonth date =>
    rw [fails] at ok
    split at ok
    · exact .units (by assumption)
    · rw [Bool.not_eq_true'] at ok
      exact .first (by assumption) ok
  | zonedUTC ns =>
    rw [fails] at ok
    split at ok
    · rw [Bool.not_eq_true'] at ok
      exact .instant (by assumption) ok
    · rename_i dates
      cases origin : Rounding.utc ns <;> rw [origin] at ok
      · cases ok
      dsimp only at ok
      rw [Bool.and_eq_true,Bool.not_eq_true'] at ok
      have civil := Rounding.utc_exact origin
      exact .calendar dates ok.1 origin civil.2 civil.1 (balanced ok.2)
  | _ => cases ok

end JsProof.Objects.Temporal.ShiftError
