import FlowTemporalDurationStringResolve

/-!
One invocation carries its result and JS value to the harness. The reverse
proof allows any address choices made by the earlier semantics. Neither the
plan nor the initial state accepts a caller-supplied result heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationStringComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Argument Call Query Statement Make Stored Ambient Expect Observed
  Converted Invocation Epoch Left Compared Env fresh reserve Answer Runs Locals)
variable {expected : Expect} {result : TemporalDurationString.Result} {e : Env}
  {p : TemporalDurationString.Program} {q : Query} {arg : Argument} {op : Call}
open TemporalShiftSeries (Locations put)
variable {loc : Locations} {flag : Bool} {items rest : List Statement}

def invoke (r : Realm) (s : Site) (e : Env) (loc : Locations) (arg : Argument) (d : Duration) :
    Call → Code S (TemporalDurationString.Result × V)
  | .fromString =>
    seq (ensure (decide (s.family = .duration))) <|
      (toDuration r (.primitive (.text arg.value)) d).bind fun i =>
        .done (.object (.duration d),.object i)
  | .compare name first =>
    seq (ensure (decide (s.family = .duration))) <|
      (resolve r e loc name).bind fun obj =>
        seq (ensure (decide (obj.1 = .duration d))) <|
          seq (comparison r first (.primitive (.text arg.value)) (.object obj.2) d) <|
            .done (.zero,.primitive (.number .posZero))
  | .arithmetic name sub =>
    (resolve r e loc name).bind fun obj =>
      seq (dispatch r s obj.2 arg) <|
        (toDuration r (.primitive (.text arg.value)) d).bind fun _ =>
          (move r sub obj.1 d).bind fun y => .done (.object y.1,.object y.2)

theorem invoke_iff :
    Flow.Runs sys (invoke r s e loc arg d op) w (result,value) t ↔
      Invocation r s e arg d w op result value t := by
  constructor
  · intro run
    cases op with
    | fromString =>
      rw [invoke,test_step,decide_eq_true_eq,Flow.Runs.bind_iff] at run
      obtain ⟨family,_,_,made,answer⟩ := run
      cases answer
      exact .fromString family (to_duration.mp made)
    | compare name first =>
      rw [invoke,test_step,decide_eq_true_eq,Flow.Runs.bind_iff] at run
      obtain ⟨family,⟨x,i⟩,_,read,tail⟩ := run
      obtain ⟨found,atObj,rfl⟩ := resolve_iff.mp read
      rw [test_step,decide_eq_true_eq,seq_iff] at tail
      obtain ⟨rfl,_,trial,answer⟩ := tail
      cases answer
      exact .compare family found (located atObj) (comparison_iff.mp trial)
    | arithmetic name sub =>
      rw [invoke,Flow.Runs.bind_iff] at run
      obtain ⟨⟨x,i⟩,_,read,tail⟩ := run
      obtain ⟨found,atObj,rfl⟩ := resolve_iff.mp read
      obtain ⟨_,entered,after⟩ := seq_iff.mp tail
      obtain ⟨member,gate,rfl⟩ := dispatch_iff.mp entered
      obtain ⟨_,_,converted,finish⟩ := Flow.Runs.bind_iff.mp after
      obtain ⟨⟨y,k⟩,_,moved,answer⟩ := Flow.Runs.bind_iff.mp finish
      cases answer
      obtain ⟨step,out⟩ := move_iff.mp moved
      exact .arithmetic found (located atObj) member gate (to_duration.mp converted) step out
  · intro ok
    cases ok with
    | fromString family made =>
      rw [invoke,test_step,decide_eq_true_eq,Flow.Runs.bind_iff]
      exact ⟨family,_,_,to_duration.mpr made,.done⟩
    | @compare name first i _ family found held trial =>
      rw [invoke,test_step,decide_eq_true_eq,Flow.Runs.bind_iff]
      obtain ⟨id,atObj⟩ := available held (loc name)
      exact ⟨family,(.duration d,id),w,resolve_iff.mpr ⟨found,atObj,rfl⟩,
        test_step.mpr ⟨decide_eq_true rfl,seq_iff.mpr ⟨_,
          comparison_iff.mpr (same_comparison (located atObj) trial),.done⟩⟩⟩
    | @arithmetic name sub i x j u y k _ found held member gate made step out =>
      rw [invoke,Flow.Runs.bind_iff]
      obtain ⟨id,atObj⟩ := available held (loc name)
      have saved := located atObj
      exact ⟨(x,id),w,resolve_iff.mpr ⟨found,atObj,rfl⟩,
        seq_iff.mpr ⟨w,dispatch_iff.mpr ⟨same_lookup held saved member,
          same_gate held saved gate,rfl⟩,
          Flow.Runs.bind_iff.mpr ⟨j,u,to_duration.mpr made,
            Flow.Runs.bind_iff.mpr ⟨(y,k),_,move_iff.mpr ⟨step,out⟩,.done⟩⟩⟩⟩

end JsProof.Test262.TemporalDurationStringComposition
