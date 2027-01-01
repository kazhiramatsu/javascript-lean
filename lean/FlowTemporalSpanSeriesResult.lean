import FlowTemporalSpanSeriesObserve

/-!
Compute and store a duration, then compare its observed fields. The initial
options read takes place in the state after the other operand was copied.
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

open TemporalDeltaComposition (Returned result result_iff)

def calculate (q : Query) (r : TemporalInvalid.Realm) (a b : Point)
    (s : Units) : Code S Unit :=
  match diff q a b s with
  | none => .blocked "unrepresentable difference"
  | some d => seq (result r d) (compareFields d q.expect)

theorem calculate_iff (hit : read q.bag a.payload.family = some s) :
    Flow.Runs sys (calculate q r a b s) w () z ↔
    ∃ d, Returned r d w z ∧ Correct q a b d s := by
  rw [calculate]
  constructor
  · intro run
    cases h : diff q a b s with
    | none => rw [h] at run; cases run
    | some d =>
      rw [h] at run
      obtain ⟨_,made,read⟩ := seq_iff.mp run
      obtain ⟨observed,rfl⟩ := output_iff.mp read
      have proof := (compute_iff (positive hit)).mp h
      exact ⟨d,result_iff.mp made,hit,proof,observed⟩
  · rintro ⟨d,made,good⟩
    unfold diff
    rw [(compute_iff (positive hit)).mpr good.semantics,seq_iff]
    exact ⟨_,result_iff.mpr made,output_iff.mpr ⟨good.observed,rfl⟩⟩

def finish (q : Query) (r : TemporalInvalid.Realm) (a b : Point)
    (opt : ObjectId) : Code S Unit :=
  (settings opt q.bag a.payload.family).bind (calculate q r a b)

def Finished (q : Query) (r : TemporalInvalid.Realm) (a b : Point)
    (opt : ObjectId) (v z : World S) : Prop :=
  ∃ s d, ReadOptions v opt q.bag a.payload.family s ∧
    Returned r d v z ∧ Correct q a b d s

theorem finish_iff :
    Flow.Runs sys (finish q r a b i) v () z ↔ Finished q r a b i v z := by
  rw [finish,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,read,run⟩
    obtain ⟨hit,h,rfl⟩ := settings_iff.mp read
    obtain ⟨d,made,ok⟩ := (calculate_iff hit).mp run
    exact ⟨_,d,h,made,ok⟩
  · rintro ⟨s,d,h,made,ok⟩
    exact ⟨_,_,settings_iff.mpr ⟨ok.settings,h,rfl⟩,
      (calculate_iff ok.settings).mpr ⟨d,made,ok⟩⟩

end JsProof.Test262.TemporalSpanSeriesComposition
