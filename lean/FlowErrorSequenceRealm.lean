import FlowErrorSequencePhases
import Test262ErrorSequence

/-!
The option proxy's has trap is selected with an ordinary Get on the
handler, retaining the original target and receiver. Descriptor effects
and callback events share a single heap through both constructor forms.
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
open ErrorSequence (Labels Event Store realm ops access onRead before initialAgg)
open GlobalVisibility (varKey)
open ErrorRender (text)
open Objects.ErrorText (messageKey)
abbrev Log := List Event
variable {h t : Store} {i j : ObjectId} {v : V} {k : Key} {s : Labels}
  {msg options : V} {c : Objects.Completion V}
  {post : Tail Log} {finish : ErrorSequence.Finish Log}

def method (s : Labels) (i : ObjectId) : Operation Log (Option ObjectId) :=
  (AnnexIteration.read (onRead s) i (varKey "has") (.object i) 1).bind fun
  | .normal (.object id) => .done (.normal (some id))
  | _ => .blocked "expected callable has trap"

def dispatch (s : Labels) : Handler Log where
  link := (ErrorSequence.proxy s).link
  method := method s
  fire id self args := .action (fun w => ErrorSequence.trap s w id self args)
    "unsupported trap arguments"

theorem dispatch_agrees (s : Labels) : Agrees (dispatch s) (ErrorSequence.proxy s) where
  link _ _ := rfl
  fire _ _ _ _ := action ..
  method i w := by
    dsimp only [dispatch,method,ErrorSequence.proxy]
    rw [sequence,AnnexIteration.read_eq]
    apply continue_eq
    rintro ⟨status,u⟩
    cases status with
    | normal value => cases value <;> rfl
    | _ => rfl

def ports (s : Labels) : Ports Log where
  has := presence (dispatch s)
  get i k := if i = 21 then .blocked "unexpected Get on proxy after abrupt has"
    else (ErrorCauseComposition.ordinary (onRead s)).get i k

theorem models (s : Labels) : Models (ports s) (access s) where
  has := presence_eq (dispatch_agrees s)
  get i k w := by
    dsimp only [ports,access]
    by_cases proxy : i = 21
    · rw [ite_eq_left proxy,ite_eq_left proxy]; rfl
    rw [ite_eq_right proxy,ite_eq_right proxy]
    exact (ErrorCauseComposition.modeled (onRead s)).get i k w

def returned : Tail Log := fun id => .done (.normal (.object id))

def run (s : Labels) (arg options : V) : Operation Log V :=
  invoke (ops s) (ports s) (onRead s) 3 arg options returned

theorem run_iff : Trace (run s msg options) h c t ↔ ErrorSequence.run s h msg options = some (c,t) := by
  have last : Implements returned ErrorSequence.finish := fun _ _ => rfl
  rw [Trace,trace_iff,run,invoke_eq (models s) last]
  exact Iff.rfl

def agg (s : Labels) (arg : V) (iterator : Tail Log) : Operation Log V :=
  (Flow.OrdinaryAccess.fresh ErrorSequence.array).bind fun _ =>
    invoke (ops s) (ports s) (onRead s) 19 arg .undef iterator

theorem agg_iff (agree : Implements post finish) :
    Trace (agg s msg post) h c t ↔ ErrorSequence.agg s h msg finish = some (c,t) := by
  rw [Trace,Flow.VM.execution_iff,agg,Flow.OrdinaryAccess.allocated,runs_iff,
    invoke_eq (models s) agree]
  exact Iff.rfl

theorem all_iff :
    (∀ iterator, Trace (agg s msg iterator) h c t) ↔
      ∀ iterator, ErrorSequence.agg s h msg iterator = some (c,t) := by
  constructor
  · intro traces f
    let body : Tail Log := fun id => Flow.ObjectEffect.lift (f id)
    have agrees : Implements body f := fun _ _ => action ..
    exact (agg_iff agrees).mp (traces body)
  · intro runs iterator
    have agrees : Implements iterator (fun id => effect (iterator id)) := fun _ _ => rfl
    exact (agg_iff agrees).mpr (runs _)

end JsProof.Test262.ErrorSequenceComposition
