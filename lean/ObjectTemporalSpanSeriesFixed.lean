import ObjectTemporalSpanSeriesUnits

/-!
Fixed-offset differences are rounded as signed nanoseconds. A reverse
rounding mode followed by negation on since agrees with rounding the
reversed difference directly. The displayed fields must recombine to
the rounded value, including any complete seven-day weeks.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.SpanSeries
open Values (Number Text)
open Precision (Fields Settings)
open Options (Measure Field)
open Rounding (Mode Civil orient)
variable {f : Family} {a b x y : Payload} {d : Duration} {since : Bool}
variable {u : Units} {k n : Int} {s t : Civil}

def group (first : Measure) (n : Int) : Duration :=
  let d := DurationTime.balance (index first - index .day) n
  if first = .week then {d with weeks := d.days.tdiv 7, days := d.days.tmod 7} else d

def elapsed (d : Duration) := d.weeks * 7 * nsPerDay + d.normalized

def fixed (since : Bool) (u : Units) (a b : Payload) : Option Duration := do
  guard (index .week ≤ index u.first)
  let size ← Rounding.scale u.last.unit
  let x ← Exact.coordinate a
  let y ← Exact.coordinate b
  let n := Precision.value since u.last.mode x y (size * u.last.increment)
  let result := group u.first n
  guard (result.valid && decide (elapsed result = n))
  return result

structure Fixed (since : Bool) (u : Units) (a b : Payload) (d : Duration) : Prop where
  supported : index .week ≤ index u.first
  valid : d.valid = true
  shape : d = group u.first (elapsed d)
  rounded : ∃ size x y, Rounding.scale u.last.unit = some size ∧
    Exact.coordinate a = some x ∧ Exact.coordinate b = some y ∧
    Rounding.Difference u.last.mode (if since then x-y else y-x)
      (size * u.last.increment) (elapsed d)

theorem fixed_correct (positive : 1 ≤ u.last.increment) (ok : fixed since u a b = some d) :
    Fixed since u a b d := by
  unfold fixed at ok
  obtain ⟨_,allowed,ok⟩ := Exact.next ok
  obtain ⟨size,scale,ok⟩ := Exact.next ok
  obtain ⟨x,src,ok⟩ := Exact.next ok
  obtain ⟨y,dst,ok⟩ := Exact.next ok
  dsimp only at ok
  obtain ⟨_,good,ok⟩ := Exact.next ok
  cases ok
  unfold guard at good allowed
  split at allowed <;> try cases allowed
  split at good <;> try cases good
  rename_i eq
  obtain ⟨valid,exactValue⟩ := Bool.and_eq_true_iff.mp eq
  have direct := Precision.direct since u.last.mode x y
    (Precision.scaled (Rounding.positive scale) positive)
  rw [← of_decide_eq_true exactValue] at direct
  exact ⟨by assumption,valid,by rw [of_decide_eq_true exactValue],_,_,_,scale,src,dst,direct⟩

end JsProof.Objects.Temporal.SpanSeries
