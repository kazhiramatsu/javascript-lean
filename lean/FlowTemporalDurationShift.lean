import FlowTemporalUTCClock
import Test262TemporalDurationTablesShift

/-!
The calendar branch recovers a unique wall-clock instant from the month
shift and elapsed remainder. PlainTime and Duration have separate wrap and
sum rules.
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

theorem balanced_iff : checkedClock n = some t ↔ Balanced n t := by
  refine ⟨Rounding.balanced,fun h => ?_⟩
  have eq : (t.ns : Int) = n % nsPerDay := by
    have r := congrArg (· % nsPerDay) h.recover
    rw [Int.add_comm,Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt h.within.1 h.within.2] at r
    exact r
  rw [checkedClock]
  dsimp only
  rw [← h.fields,h.valid,decide_eq_true eq]
  rfl

theorem advance_iff :
    Add.advance f sub d a = some c ↔ ∃ b, Add.Record f a sub d b c := by
  refine ⟨Add.record,?_⟩
  rintro ⟨b,h⟩
  have ready : Rounding.suitable a 1 (Constrain.count sub d) = true := by
    unfold Rounding.suitable
    dsimp only
    rw [← h.calendar.add]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.calendar.index,h.calendar.valid⟩
  unfold Add.advance
  dsimp only
  rw [guard,ite_eq_left ready]
  dsimp only [_root_.Bind.bind,Option.bind,Pure.pure]
  rw [← h.calendar.add,guard,ite_eq_left h.range]
  exact TemporalCivilOrder.utc_iff.mpr ⟨h.target,h.time⟩

theorem added_iff : Add.compute x sub d = some y ↔ Add.Added x sub d y := by
  refine ⟨Add.computed,fun ok => ?_⟩
  obtain ⟨a,b,c,start,valid,moved,output⟩ := ok.witness
  rw [Add.compute,ok.start,ok.operand,ok.units,start]
  dsimp only [_root_.Bind.bind,Option.bind,Pure.pure,guard,ite_true,Bool.true_and]
  rw [ite_eq_left valid]
  dsimp only
  rw [advance_iff.mpr ⟨_,moved⟩]
  exact Constrain.returned_iff.mpr output

theorem sum_iff : DurationTime.sum d sub e = some z ↔ DurationTime.Sum d sub e z := by
  refine ⟨DurationTime.summed,fun ok => ?_⟩
  rw [DurationTime.sum]
  dsimp only
  rw [← ok.shape,ok.left,ok.right,ok.timeLeft,ok.timeRight,ok.valid]
  rfl

end JsProof.Test262.TemporalDurationMath
