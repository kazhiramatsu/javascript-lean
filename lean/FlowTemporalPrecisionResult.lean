import FlowTemporalPrecisionOptions

/-!
Method result and assertion. The sole inputs to the arithmetic are
the selected direction, the validated settings and the two branded
values. Both assertion forms run after creation of the duration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecisionComposition
open Objects Objects.Temporal TemporalPrecision
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live)
open TemporalRound (Point Held Created)
open TemporalDelta (Pair site operand)
open TemporalConstruct (Literal)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open Values (Text)
open Precision (Fields Settings)
variable {S : Type} {w t u v z : World S} {r : TemporalInvalid.Realm}
  {strict helper since : Bool} {p : TemporalPrecision.Program}
  {sys : Machine S} {i j k fn : ObjectId} {a b : Point}
  {q : Query} {s : Settings} {bag : Bag} {d : Duration} {f : Family}
  {ctx : Context} {loc dest : Env ObjectId}

open TemporalDeltaComposition (result result_iff Returned valid)

def calculate (q : Query) (r : TemporalInvalid.Realm) (a b : Point)
    (s : Settings) : Code S Unit :=
  match Precision.compute q.since s a.payload b.payload with
  | none => .blocked "unrepresentable difference"
  | some d => seq (result r d) (checkOutput d q.expect)

theorem calculate_iff (same : a.payload.family = b.payload.family)
    (valid : b.payload.valid = true) (hit : q.bag.settings a.payload.family = some s) :
    Flow.Runs sys (calculate q r a b s) w () z ↔
    ∃ d, Returned r d w z ∧ Correct q a b d s := by
  rw [calculate]
  constructor
  · intro run
    cases h : Precision.compute q.since s a.payload b.payload with
    | none => rw [h] at run; cases run
    | some d =>
      rw [h] at run
      obtain ⟨_,made,read⟩ := seq_iff.mp run
      obtain ⟨observed,rfl⟩ := output_iff.mp read
      have proof := (compute_iff same valid (positive hit)).mp h
      exact ⟨d,result_iff.mp made,hit,proof,proof.valid,observed⟩
  · rintro ⟨d,made,good⟩
    rw [(compute_iff same valid (positive hit)).mpr good.semantics,seq_iff]
    exact ⟨_,result_iff.mpr made,output_iff.mpr ⟨good.observed,rfl⟩⟩

def finish (q : Query) (r : TemporalInvalid.Realm) (a b : Point)
    (opt : ObjectId) : Code S Unit :=
  (settings opt q.bag a.payload.family).bind (calculate q r a b)

def Finished (q : Query) (r : TemporalInvalid.Realm) (a b : Point)
    (opt : ObjectId) (v z : World S) : Prop :=
  ∃ s d, ReadOptions v opt q.bag a.payload.family s ∧
    Returned r d v z ∧ Correct q a b d s

theorem finish_iff (ctx : Pair r w a b i j) :
    Flow.Runs sys (finish q r a b k) v () z ↔ Finished q r a b k v z := by
  rw [finish,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,read,run⟩
    obtain ⟨hit,h,rfl⟩ := settings_iff.mp read
    obtain ⟨d,made,ok⟩ := (calculate_iff ctx.same (valid ctx.right) hit).mp run
    exact ⟨_,d,h,made,ok⟩
  · rintro ⟨s,d,h,made,ok⟩
    exact ⟨_,_,settings_iff.mpr ⟨ok.settings,h,rfl⟩,
      (calculate_iff ctx.same (valid ctx.right) ok.settings).mpr ⟨d,made,ok⟩⟩

end JsProof.Test262.TemporalPrecisionComposition
