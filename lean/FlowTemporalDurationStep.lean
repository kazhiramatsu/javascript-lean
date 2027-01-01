import FlowTemporalDurationShift

/-!
The declarative shift relation and the executable operation agree on every
payload, including the special handling of date fields for PlainTime.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationMath
open Objects.Temporal
open Rounding (Civil Balanced checkedClock orient)
open TemporalDurationTables (Advanced step advanced)
variable {a b c : Civil} {x y : Payload} {f : Family} {sub : Bool} {d e z : Duration}
  {n : Int} {t : Time}

theorem shift_iff : DurationTime.shift x sub d = some y ↔ DurationTime.Shift sub d x y := by
  refine ⟨DurationTime.shifted,fun ok => ?_⟩
  cases ok with
  | duration h => rw [DurationTime.shift,sum_iff.mpr h];rfl
  | instant fixed zero good eq =>
    have same := Int.sub_eq_iff_eq_add'.mp eq
    rw [DurationTime.shift]
    dsimp only
    rw [← same,fixed,decide_eq_true zero,good]
    rfl
  | time fixed wrapped =>
    rw [DurationTime.shift,ite_eq_left fixed,balanced_iff.mpr wrapped]
    rfl
  | civil h =>
    have units := h.units
    cases x <;> first | exact added_iff.mpr h | cases units

theorem advanced_iff : step sub d x = some y ↔ Advanced sub d x y := by
  refine ⟨advanced,fun ok => ?_⟩
  cases ok with
  | clock h => rw [TemporalDurationTables.step,balanced_iff.mpr h];rfl
  | other notTime h => cases x <;> first | exact shift_iff.mpr h | exact False.elim (notTime rfl)

end JsProof.Test262.TemporalDurationMath
