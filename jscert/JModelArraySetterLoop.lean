import JModelArraySetterMethods
import JModelCallbackEvent

/-! Assemble requests in source order. The observed traversal has both
the replacement VM's exact event log and a replay of the same trail in
the callback profile, for arbitrary pre-existing logs. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open Test262.CallbackScripts (Frame Table Part Operand)
open Objects.ArrayCallback (Invocation boolean truth)
variable {f : Frame} {fs : Table} {c : CallbackScripts.Call}

open SearchEffects.HookFlow (input input_effect list_effect)
open Flow.Callback.Replacement (Methods Models)
open Objects.ArrayCallback (Request Trail)

def receiver (c : CallbackScripts.Call) (i : ObjectId) : Code V :=
  match c.explicit with
  | none => .done (.object i)
  | some v => input v

theorem receiver_effect (c i h) : effect (receiver c i) h = c.receiver i h := by
  unfold receiver CallbackScripts.Call.receiver
  cases c.explicit with
  | none => rfl
  | some v => exact input_effect v h

def request (c : CallbackScripts.Call) : Code ArrayCallback.Request :=
  (input c.holder).bind fun
  | .object i => .read fun ready =>
      insist (ArrayScripts.isArray (SearchEffects.project ready) i) <|
      (receiver c i).bind fun self =>
      (Flow.Events.compile input c.args).bind fun vs =>
        .done (CallbackScripts.arguments c.method self vs)
  | _ => .blocked "callback method holder is not an object"

theorem request_effect (c h) : effect (request c) h = c.request h := by
  rw [request,CallbackScripts.Call.request]
  apply receiving (input_effect c.holder h)
  intro target ready
  cases target with
  | object id =>
    rw [effect]
    apply Flow.Linear.Gate.allowed
    intro _
    apply receiving (receiver_effect c id ready)
    intro _ next
    apply receiving (list_effect input_effect c.args next)
    intros
    rfl
  | _ => rfl

def call (m : Methods SetterScripts.State) (ops : ArrayCallback.Ops SetterScripts.State)
    (c : CallbackScripts.Call) : ResultCode V :=
  (request c).bind fun r => Flow.Callback.Replacement.invoke m ops r SearchScripts.budget

theorem call_effect {m ops} (ok : Models m ops) (c h) :
    effect (call m ops c) h = (c.request h).bind fun (r,t) =>
      ArrayCallback.invoke ops t r SearchScripts.budget := by
  rw [call]
  apply receiving (request_effect c h)
  exact fun r t => effect_of_implements (Flow.Callback.Replacement.invoke_iff ok r _) t

def Monitored (entries : Registry) (fs : Table) (r : ArrayCallback.Request) (start : Realm)
    (tr : Trail SetterScripts.State) : Prop :=
  CallbackSegment.Bounded (SetterScripts.ops entries fs) start r SearchScripts.budget tr ∧
  ∀ log, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Callback.Replacement.program (methods entries fs)
      (SetterScripts.ops entries fs) r SearchScripts.budget) ⟨start,log⟩)
    (Flow.VM.start (.done tr.result) (CallbackSegment.after tr log))

theorem monitored_iff {r tr} : Monitored entries fs r h tr ↔
    ArrayCallback.Executes (SetterScripts.ops entries fs) h r tr ∧
      tr.events.length ≤ SearchScripts.budget := by
  refine ⟨fun proof => CallbackSegment.bounded_iff.mp proof.1,fun proof => ?_⟩
  have bound := CallbackSegment.bounded_iff.mpr proof
  exact ⟨bound,fun _ => (Flow.Callback.Replacement.monitored (models entries fs)).mpr
    ⟨_,CallbackSegment.run_iff.mp bound,rfl,rfl⟩⟩

def observed (entries : Registry) (fs : Table) := call (methods entries fs) (SetterScripts.ops entries fs)

theorem observed_iff {out} : Runs machine (observed entries fs c) h out t ↔
    ∃ r start tr, Runs machine (request c) h r start ∧ Monitored entries fs r start tr ∧
      tr.result = out ∧ tr.heap = t := by
  rw [runs_iff,observed,call_effect (models entries fs),Assign.bind_some_iff]
  constructor
  · rintro ⟨⟨r,start⟩,input,ran⟩
    obtain ⟨tr,steps,bound,eq⟩ := ArrayCallback.invoke_iff.mp ran
    cases eq
    refine ⟨r,start,tr,?_,monitored_iff.mpr ⟨steps,bound⟩,rfl,rfl⟩
    rw [runs_iff,request_effect]
    exact input
  · rintro ⟨r,start,tr,input,done,rfl,rfl⟩
    rw [runs_iff,request_effect] at input
    obtain ⟨steps,bound⟩ := monitored_iff.mp done
    exact ⟨_,input,ArrayCallback.invoke_iff.mpr ⟨tr,steps,bound,rfl⟩⟩

end JsProof.JSCert.Registered.ArraySetterVM
