import FlowErrorSequenceProxy
import FlowErrorAbruptMessage
import Test262ErrorSequencePhases

/-!
A constructor reads its prototype and allocates the receiver before the
message coercion can run. A failure in either message conversion or
cause installation prevents entry to any caller-supplied tail plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorSequenceComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorTextComposition (Operation)
open ErrorCauseComposition (Ports Models next_eq)
open Objects (Heap ObjectId Key)
open Flow.ObjectEffect (next)
open Values (Text)
open ErrorCause (V causeKey)
variable {S : Type} {h t : Heap S} {i j : ObjectId} {v : V} {k : Key}

open ErrorCauseComposition (install install_eq)
open ErrorAbruptComposition (initMessage init_eq)
open GlobalVisibility (varKey)
open Flow.OrdinaryAccess (fresh)

abbrev Tail (S : Type) := ObjectId → Operation S V

def phases (ops : Objects.Strings.Ops S) (port : Ports S) (i : ObjectId)
    (message options : V) (post : Tail S) : Operation S V :=
  next (initMessage ops i message) fun _ => next (install port i options) fun _ => post i

variable {port : Ports S} {ops : Objects.Strings.Ops S}
  {access : ErrorCause.Access S} {post : Tail S} {finish : ErrorSequence.Finish S}
  {options msg : V} {c : Objects.Completion V} {call : Objects.Calls S}

def Implements (post : Tail S) (finish : ErrorSequence.Finish S) : Prop :=
  ∀ i w, effect (post i) w = finish i w

theorem phases_eq (models : Models port access) (agrees : Implements post finish)
    (ops : Objects.Strings.Ops S) (i : ObjectId) (message options : V) (w : Heap S) :
    effect (phases ops port i message options post) w =
      ErrorSequence.phases ops access i message options finish w :=
  next_eq (init_eq ..) (fun _ t => next_eq (install_eq models i options t)
    (fun _ => agrees i))

theorem phases_iff (models : Models port access) (agrees : Implements post finish) :
    Trace (phases ops port i msg options post) h c t ↔
      ErrorSequence.Completed ops access i msg options finish h (c,t) := by
  rw [Trace,trace_iff,phases_eq models agrees,ErrorSequence.phases_iff]

theorem interrupted (before : Trace (initMessage ops i msg) h (.normal ()) t)
    {u : Heap S} (failed : Trace (install port i options) t (.throwValue v) u) :
    Trace (phases ops port i msg options post) h (.throwValue v) u := by
  rw [Trace,trace_iff] at before failed
  rw [Trace,trace_iff,phases,next,sequence,before]
  dsimp only [Bind.bind,Option.bind,Flow.ObjectEffect.continueWith]
  rw [next,sequence,failed]; rfl

def invoke (ops : Objects.Strings.Ops S) (port : Ports S) (dispatch : Objects.Calls S)
    (ctor : ObjectId) (message options : V) (post : Tail S) : Operation S V :=
  (AnnexIteration.read dispatch ctor (varKey "prototype") (.object ctor) 1).bind fun
  | .normal (.object proto) =>
    (fresh (ErrorRender.make proto none)).bind fun id =>
      phases ops port id message options post
  | _ => .blocked "expected a constructor with object prototype"

theorem invoke_eq (models : Models port access) (agrees : Implements post finish)
    (ops : Objects.Strings.Ops S) (call : Objects.Calls S) (ctor : ObjectId)
    (message options : V) (w : Heap S) :
    effect (invoke ops port call ctor message options post) w =
      ErrorSequence.invoke ops access call w ctor message options finish := by
  rw [invoke,sequence,AnnexIteration.read_eq,ErrorSequence.invoke]
  apply continue_eq
  rintro ⟨status,w⟩
  cases status with
  | normal value =>
    cases value with
    | object p =>
      rw [sequence]
      exact phases_eq models agrees ops w.nodes.length message options
        (w.allocate (ErrorRender.make p none)).2
    | _ => rfl
  | _ => rfl

end JsProof.Test262.ErrorSequenceComposition
