import FlowTemporalDurationStringInvoke

/-!
Resolve the requested operation, form and parse the string, enter the
method or static operation, then inspect its returned JS value. The operand
grammar is checked against the completed text of a joined argument.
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

open TemporalDurationGraphComposition (observe observe_iff)
open TemporalWorld (path_step)

def answer (strict helper : Bool) (r : Realm) (s : Site) (e : Env)
    (loc : Locations) (q : Query) : Code S Unit :=
  seq (ensure (decide (q.expected.helper = helper ∧ q.call.op = s.op))) <|
    seq (TemporalWorld.path strict {} r.root r.fn s.target) <|
      seq (ensure (r.calls r.fn)) <|
        (pick (DurationLiteral.parse q.arg.value)).bind fun d =>
          seq (ensure d.valid) <|
            (invoke r s e loc q.arg d q.call).bind fun out =>
              observe r s out.1 out.2 q.expected

theorem answer_iff :
    Flow.Runs sys (answer strict helper r s e loc q) w () t ↔ Answer strict helper r s e q w t := by
  rw [answer,test_step,decide_eq_true_eq,path_step,test_step,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨kind,op⟩,resolved,callable,d,_,read,tail⟩
    obtain ⟨hit,rfl⟩ := pick_iff.mp read
    rw [test_step,Flow.Runs.bind_iff] at tail
    obtain ⟨valid,⟨result,v⟩,_,ran,seen⟩ := tail
    obtain ⟨look,rfl⟩ := observe_iff.mp seen
    exact ⟨kind,op,resolved,callable,d,result,v,TemporalDurationParse.parse_iff.mp hit,
      valid,invoke_iff.mp ran,look⟩
  · intro old
    obtain ⟨d,result,v,parsed,valid,ran,look⟩ := old.ran
    exact ⟨⟨old.harness,old.op⟩,old.resolution,old.callable,d,w,
      pick_iff.mpr ⟨TemporalDurationParse.parse_iff.mpr parsed,rfl⟩,
      test_step.mpr ⟨valid,Flow.Runs.bind_iff.mpr ⟨(result,v),t,
        invoke_iff.mpr ran,observe_iff.mpr ⟨look,rfl⟩⟩⟩⟩

def cost : Call → Nat
  | .fromString => 1
  | _ => 2

open TemporalDurationGraphComposition (converted)

theorem invocation_frame (run : Invocation r s e arg d w op result value t) :
    Frame w t (cost op) := by
  cases run with
  | fromString _ got => exact (allocation_frame (converted got)).2
  | compare _ _ _ trial =>
    obtain ⟨_,_,_,a,b,_⟩ := trial
    exact combine (allocation_frame (converted a)).2 (allocation_frame (converted b)).2
  | arithmetic _ _ _ _ got _ made =>
    exact combine (allocation_frame (converted got)).2 (allocation_frame made).2

theorem answer_frame (run : Answer strict helper r s e q w t) :
    Frame w t (cost q.call) := by
  obtain ⟨_,_,_,_,_,ran,_⟩ := run.ran
  exact invocation_frame ran

end JsProof.Test262.TemporalDurationStringComposition
