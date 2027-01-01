import FlowTemporalDurationStringAnswer

/-!
A statement returns the complete lexical state for later instructions.
A declared result name is reserved with no readable payload. Only an
observation switches on the mandatory end-of-program success flag.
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
variable {item : Statement}

structure Bindings where
  seen : Bool
  env : Env
  loc : Locations

variable {state dest : Bindings}

def instruction (strict helper : Bool) (r : Realm) (s : Site) (state : Bindings) :
    Statement → Code S Bindings
  | .bind name x =>
    seq (ensure (fresh state.env name)) <|
      seq (ensure (decide (x.family = s.family))) <|
        (pick x.evaluate).bind fun y =>
          (make r y).bind fun i =>
            .done ⟨state.seen,(name,some y)::state.env,put state.loc name i⟩
  | .observe q =>
    seq (answer strict helper r s state.env state.loc q) <|
      (pick (reserve state.env q.result)).bind fun next => .done ⟨true,next,state.loc⟩

inductive Step (strict helper : Bool) (r : Realm) (s : Site) (state : Bindings) (w : World S) :
    Statement → Bindings → World S → Prop where
  | bind {name input x i t} : fresh state.env name = true → input.family = s.family →
      input.evaluate = some x → input.Valid x → Make r w x i t →
      Step strict helper r s state w (.bind name input)
        ⟨state.seen,(name,some x)::state.env,put state.loc name i⟩ t
  | observe {q next t} : Answer strict helper r s state.env q w t →
      reserve state.env q.result = some next →
      Step strict helper r s state w (.observe q) ⟨true,next,state.loc⟩ t

theorem instruction_iff :
    Flow.Runs sys (instruction strict helper r s state item) w dest t ↔
      Step strict helper r s state w item dest t := by
  constructor
  · intro run
    cases item with
    | bind name input =>
      rw [instruction,test_step,test_step,decide_eq_true_eq,Flow.Runs.bind_iff] at run
      obtain ⟨new,kind,_,_,read,tail⟩ := run
      obtain ⟨hit,rfl⟩ := pick_iff.mp read
      obtain ⟨_,_,made,returned⟩ := Flow.Runs.bind_iff.mp tail
      cases returned
      exact .bind new kind hit (TemporalConstruct.valid hit) (make_iff.mp made)
    | observe q =>
      rw [instruction,seq_iff] at run
      obtain ⟨_,seen,tail⟩ := run
      obtain ⟨_,_,bound,returned⟩ := Flow.Runs.bind_iff.mp tail
      obtain ⟨hit,rfl⟩ := pick_iff.mp bound
      cases returned
      exact .observe (answer_iff.mp seen) hit
  · intro step
    cases step with
    | bind new kind hit _ made =>
      rw [instruction,test_step,test_step,decide_eq_true_eq,Flow.Runs.bind_iff]
      exact ⟨new,kind,_,_,pick_iff.mpr ⟨hit,rfl⟩,
        Flow.Runs.bind_iff.mpr ⟨_,_,make_iff.mpr made,.done⟩⟩
    | observe seen bound =>
      rw [instruction,seq_iff]
      exact ⟨_,answer_iff.mpr seen,Flow.Runs.bind_iff.mpr ⟨_,_,pick_iff.mpr ⟨bound,rfl⟩,.done⟩⟩

end JsProof.Test262.TemporalDurationStringComposition
