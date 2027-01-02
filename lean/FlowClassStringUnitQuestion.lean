import FlowClassStringUnitInput
import FlowSeries

/-! Separate the suffix addition from the single-unit conversion. Evaluate
    the left expression before evaluating the right expression. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringUnits.UnitFlow
open Values (Text Number)
open GeneratorMeta (V key)
open Objects (Heap ObjectId)
open Objects.Strings.Series (fromCode single addition Sum)
open Objects.Assign (indexKey)
open Flow.Linear (effect sequence machine insist fetch expectTrue Confirms)
open Flow.Linear.Query (Reads)
open AccessorCatalogue (realm callable)

def expression : Expr → Code Text
  | .literal s => .done s
  | .apply x suffix => (invoke x).bind fun s => .done (StringUnits.append s suffix)

theorem expression_effect (e h) : Reads h (expression e) (eval e) := by
  cases e with
  | literal => rfl
  | apply x suffix =>
    rw [eval,expression]
    exact (invoke_effect x h).bind fun _ => rfl

def question (q : Question) : Code Unit :=
  (expression q.lhs).bind fun a => (expression q.rhs).bind fun b =>
    expectTrue (decide (a = b))

theorem question_effect (q h) : Reads h (question q) (equal q) := by
  rw [question,equal]
  apply (expression_effect q.lhs h).bind
  intro a
  apply (expression_effect q.rhs h).bind
  intro b
  rw [Reads,Confirms.test]
  by_cases hit : a = b
  · rw [decide_eq_true hit,guard,ite_eq_left hit]
    rfl
  rw [decide_eq_false hit,guard,ite_eq_right hit]
  rfl

theorem series_effect (qs h) : Reads h (Flow.Series.compile question qs) (series qs) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [series,Flow.Series.compile]
    exact (question_effect q h).bind fun _ => ih

theorem series_iff {qs h t} :
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (Flow.Series.compile question qs) h) (Flow.VM.start (.done ()) t) ↔
      (∀ q ∈ qs, Agrees q) ∧ t = h := by
  rw [(series_effect qs h).trace,StringUnits.series_iff]

end JsProof.Test262.StringUnits.UnitFlow
