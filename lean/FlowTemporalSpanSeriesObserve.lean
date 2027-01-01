import FlowTemporalSpanSeriesOptions

/-!
The helper compares the Number projection of each field. The accepted integer
syntax can exceed the exact Number range, so an integer equality here would
strengthen the script's comparison.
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

variable {actual expected : List Literal}

def fields : List Literal → List Literal → Code S Unit
  | [],[] => .done ()
  | a::rest,b::tail => seq (ensure (integer b)) <|
      seq (ensure (decide (a.value = b.value))) (fields rest tail)
  | [],_::_ | _::_,[] => .blocked "duration field count"

theorem fields_iff : Flow.Runs sys (fields actual expected) w () t ↔
    expected.all integer = true ∧ numbers actual = numbers expected ∧ w = t := by
  induction actual generalizing expected with
  | nil =>
    cases expected with
    | nil => simp only [fields,Flow.Runs.done_iff,List.all_nil,true_and]
    | cons =>
      rw [fields,numbers,numbers,List.map_nil,List.map_cons]
      exact ⟨fun bad => (by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩
  | cons a rest ih =>
    cases expected with
    | nil =>
      rw [fields,numbers,numbers,List.map_nil,List.map_cons]
      exact ⟨fun bad => (by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩
    | cons b tail =>
      rw [fields,test_step,test_step,decide_eq_true_eq,ih,List.all_cons,Bool.and_eq_true]
      simp only [numbers,List.map_cons,List.cons.injEq]
      exact ⟨fun ⟨num,same,nums,rest,endState⟩ => ⟨⟨num,nums⟩,⟨same,rest⟩,endState⟩,
        fun ⟨⟨num,nums⟩,⟨same,rest⟩,endState⟩ => ⟨num,same,nums,rest,endState⟩⟩

def compareFields (d : Duration) (expected : List Literal) : Code S Unit :=
  match TemporalHelpers.observe (.duration d) with
  | some (.duration,actual) => fields actual expected
  | _ => .blocked "not a duration"

theorem output_iff : Flow.Runs sys (compareFields d expected) w () t ↔
    Observed d expected ∧ w = t := by
  change Flow.Runs sys (fields (d.fields.map Literal.integer) expected) w () t ↔ _
  rw [fields_iff]
  exact ⟨fun ⟨nums,same,endState⟩ =>
    ⟨observed (Bool.and_eq_true_iff.mpr ⟨nums,decide_eq_true same⟩),endState⟩,
    fun ⟨ok,endState⟩ => ⟨(by rw [Values.checked_all];exact ok.canonical),ok.same,endState⟩⟩

end JsProof.Test262.TemporalSpanSeriesComposition
