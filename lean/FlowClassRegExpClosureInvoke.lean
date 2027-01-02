import FlowClassRegExpClosureBody

/-! Both accessors and direct calls execute the captured body with its exact receiver and argument list. The total accessor convention uses a thrown undefined only for an unavailable inner execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpClosures.ClosureFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (receiving changed)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (load load_effect path path_effect resolves assign assign_effect assigned)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpProtocol.ProtocolFlow (observe observe_iff)
open RegExpArray.ArrayFlow (create_effect)
open RegExpIterator (functionPrototype)
open Values (Datum Text)

def invokePlan (x : Frame) (i : ObjectId) (a : Activation) : OutcomeCode V :=
  fetch (x.method i) fun b => body a b.result b.actions

theorem invoke_effect (x i a h) : effect (invokePlan x i a) h = invoke x i a h := by
  rw [invokePlan,invoke]
  apply Reads.visit
  intro b
  exact body_effect ..

theorem invoke_iff {x i a h out t} :
    Runs machine (invokePlan x i a) h out t ↔ Invoked x i a h (out,t) := by
  refine ⟨?_,?_⟩
  · intro run
    rw [Flow.Linear.runs_iff,invoke_effect] at run
    exact invoked run
  rintro ⟨b,found,executed⟩
  rw [invokePlan,found]
  exact body_iff.mpr executed

def accessPlan (x : Frame) : Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun i self args =>
  Flow.Linear.onBlocked (invokePlan x i ⟨self,args⟩) (.done (.throwValue .undef))

theorem accesses (x) : Flow.OrdinaryAccess.Dispatches machine (accessPlan x) (access x) := by
  intro i self args h out t
  dsimp only
  rw [Flow.Linear.runs_iff,accessPlan,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,
    invoke_effect,access]
  cases invoke x i ⟨self,args⟩ h <;> rfl

theorem supported {x i self args h out t}
    (run : Runs machine (accessPlan x i self args) h out t)
    (handled : (out,t) ≠ unsupported h) :
    Runs machine (invokePlan x i ⟨self,args⟩) h out t :=
  invoke_iff.mpr (accessed (Option.some.inj ((accesses x i self args).mp run)) handled)

def callPlan (x : Frame) (f self : V) (args : List V) : OutcomeCode V :=
  match f with
  | .object i =>
    if (x.method i).isSome then invokePlan x i ⟨self,args⟩
    else StringCalls.ArgumentFlow.applyMethod f self
  | _ => .blocked "callee is not an object"

theorem call_effect (x f self args h) :
    effect (callPlan x f self args) h = call x h f self args := by
  cases f with
  | object i =>
    dsimp only [callPlan,call]
    cases (x.method i).isSome with
    | true => exact invoke_effect ..
    | false => exact StringCalls.ArgumentFlow.apply_effect (.object i) self args h
  | _ => rfl

end JsProof.Test262.RegExpClosures.ClosureFlow
