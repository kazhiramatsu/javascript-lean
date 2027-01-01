import FlowTemporalDurationParse
import FlowTemporalDurationStep
import FlowTemporalTypesDuration
import FlowTemporalAccessorInput
import FlowTemporalTextEntry
import FlowTemporalEvaluateCore
import Test262TemporalShiftSeries

/-!
Recover a parsed duration, a fully read record or a regulated calendar
object. Required fields and the initial calendar reference are checked
independently from the result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeriesComposition
open Objects Objects.Temporal TemporalShiftSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make fresh lookup Env reserve)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
  {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
  {b : Base} {arg : Operand} {q : Query} {p : TemporalShiftSeries.Program} {xs : Bag} {text : Text}
  {m : Host} {loc : Locations} {name : String} {val : V} {sys : Machine S}

variable {ks : List Part}

private theorem recognized (ok : ∃ k ∈ ks, (TemporalTypes.lookup k xs).isSome = true) :
    ks.any (fun k => (TemporalTypes.lookup k xs).isSome) = true := by
  induction ks with
  | nil => obtain ⟨_,h,_⟩ := ok;cases h
  | cons k ks ih =>
    rw [List.any_cons,Bool.or_eq_true]
    obtain ⟨a,mem,hit⟩ := ok
    cases mem with
    | head => exact .inl hit
    | tail _ more => exact .inr (ih ⟨a,more,hit⟩)

theorem contents_iff : record xs = some d ↔ Contents xs d := by
  refine ⟨contents,fun h => ?_⟩
  have done : TemporalShiftSeries.exact xs = true := by
    rw [TemporalShiftSeries.exact,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨h.numbers,h.unique⟩,recognized h.recognized⟩,h.scan⟩
  rw [record,done,← h.fields,h.valid]
  rfl

theorem span_iff : span text = some d ↔ DurationLiteral.Parsed text d ∧ d.valid = true := by
  refine ⟨parsed,?_⟩
  rintro ⟨parse,good⟩
  rw [span,TemporalDurationParse.parse_iff.mpr parse,Option.bind_some,ite_eq_left good]

theorem regulated_iff {update : Bool} {start : Rounding.Civil} :
    TemporalDefault.fields f update xs start = some x ↔
      TemporalDefault.Regulated f update xs start x := by
  refine ⟨TemporalDefault.regulated,fun h => ?_⟩
  have good : TemporalDefault.combinations f update xs start = true := by
    simp only [TemporalDefault.combinations,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨h.someKey,h.only⟩,h.scan⟩,h.required⟩,h.standard⟩
  rw [TemporalDefault.fields,guard,ite_eq_left good]
  exact Constrain.returned_iff.mpr h.result

def prepareBag (m : Host) (xs : Bag) (keys : List Part) : Code S Unit :=
  (TemporalFields.build m.base xs).bind fun i => TemporalFields.proceed i xs keys

theorem prepared_iff :
    Flow.Runs sys (prepareBag m xs ks) w () t ↔ ∃ j, Prepared m xs ks w t j := by
  rw [prepareBag,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨id,_,first,rest⟩
    obtain ⟨reads,rfl⟩ := TemporalFields.proceed_iff.mp rest
    have made := TemporalFields.build_iff.mp first
    obtain ⟨ext,held⟩ := TemporalFields.retained made
    exact ⟨id,made,held,reads,ext⟩
  · rintro ⟨id,h⟩
    exact ⟨id,t,TemporalFields.build_iff.mpr h.made,TemporalFields.proceed_iff.mpr ⟨h.reads,rfl⟩⟩

end JsProof.Test262.TemporalShiftSeriesComposition
