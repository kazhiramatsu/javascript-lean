import FlowTemporalUTCBalance
import FlowTemporalPrecisionPost
import FlowTemporalEvaluateCore
import FlowTemporalTextEntry
import Test262TemporalSpanSeries

/-!
Calendar differences recover both local clocks, the month boundary and the elapsed remainder.
Fixed differences recover the rounded total before regrouping its fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeriesComposition
open Objects Objects.Temporal TemporalSpanSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound Env Context)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalShiftSeries (Host Api)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u v z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict since : Bool} {q : Query} {s : Units}
  {d : Duration} {ctx : Context} {loc dest : Env ObjectId} {bag : Bag} {sys : Machine S}
  {arg : Operand} {p : TemporalSpanSeries.Program} {src : Source} {x : String} {value : V}

open SpanSeries
open TemporalCivilOrder (utc_iff exact_calendar_iff)
variable {h k : Int} {left right : Payload} {civil : Rounding.Civil}

theorem wall_iff : wall h left = some civil ↔ Local h civil left := by
  refine ⟨local_time,?_⟩
  intro ok
  cases ok with
  | zoned valid exact => exact utc_iff.mpr ⟨valid,exact⟩
  | plain same hit =>
    subst h
    cases left with
    | zonedUTC => rw [wall,Int.add_zero]; exact hit
    | _ => exact hit

theorem calendar_iff :
    calendar since s h left right = some d ↔ Calendar since s h left right d := by
  refine ⟨calendar_correct,fun ok => ?_⟩
  obtain ⟨x,y,e,first,second,result,units,_,_⟩ := ok.localFields
  have select : precise left.family s = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ok.first,decide_eq_true ok.exact⟩
  rw [SpanSeries.calendar,guard,ite_eq_left select,wall_iff.mpr first,wall_iff.mpr second]
  dsimp only [_root_.Bind.bind,Option.bind,Pure.pure]
  rw [exact_calendar_iff.mpr result]
  dsimp only
  rw [← units,guard,ite_eq_left ok.valid]
  rfl

theorem fixed_iff (positive : 1 ≤ s.last.increment) :
    fixed since s left right = some d ↔ Fixed since s left right d := by
  refine ⟨fixed_correct positive,fun ok => ?_⟩
  obtain ⟨size,x,y,width,lhs,rhs,chosen⟩ := ok.rounded
  have eq := TemporalPrecisionComposition.multiple_value
    (Rounding.positive width) positive chosen
  rw [fixed,guard,ite_eq_left ok.supported,width,lhs,rhs]
  dsimp only [_root_.Bind.bind,Option.bind,Pure.pure]
  rw [← eq,← ok.shape,guard,ok.valid,decide_eq_true rfl]
  rfl

theorem compute_iff (positive : 1 ≤ s.last.increment) :
    compute since s h k left right = some d ↔ SpanSeries.Result since s h k left right d := by
  refine ⟨result positive,fun ok => ?_⟩
  rw [compute,guard,ite_eq_left ⟨ok.same,ok.dateZone⟩]
  dsimp only [_root_.Bind.bind,Option.bind,Pure.pure]
  rcases ok.method with date | time
  · have lt : index s.first < index .week := by
      rcases date.first with year | month
      · rw [year]; decide
      · rw [month]; decide
    rw [ite_eq_left lt]
    exact calendar_iff.mpr date
  · rw [ite_eq_right (Nat.not_lt.mpr time.supported)]
    exact (fixed_iff positive).mpr time

end JsProof.Test262.TemporalSpanSeriesComposition
