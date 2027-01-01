import FlowAsyncPromiseCapabilityProgram
import FlowLinearLaunchCheck
import FlowLinearIsolate
import Test262AsyncPromiseCapabilityDispatch

/-!
Move only the native heap into the reactive machine. All previous
actions and the source result remain attached to the launch receipt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseCapabilityComposition
open AsyncPromiseCapability hiding Flow
open PromiseMethod (Pair World Job)
open Flow.Linear (Code effect store fetch insist expansion)
open Flow.Linear.Builder (Fragment)
open Async (Outcome)


def start (f : File) : Code World Ready :=
  (Flow.Linear.isolate {} (program f).code).bind fun result =>
    .write result.2.world (.done ⟨result.1,result.2⟩)

theorem start_iff {f : File} {ready : Ready} :
    effect (start f) {} = some (ready,ready.state.world) ↔ f.launch = some ready := by
  rw [start,Flow.Linear.sequence,Flow.Linear.isolate_eq,← launch_iff,Flow.Linear.trace_iff]
  cases effect (program f).code {} with
  | none => constructor <;> intro h <;> cases h
  | some r =>
    cases r
    cases ready
    constructor <;> intro h <;> cases h <;> rfl

def customCall (r : Outcome) : Code World Unit :=
  (PromiseMethodComposition.callback ⟨1,PromiseMethod.value r⟩ (receiver r)).bind fun result =>
    match result with
    | .fulfilled _ => .done ()
    | .rejected _ => .blocked "external resolver threw"

theorem custom_eq (w : World) (r : Outcome) : store (customCall r) w = externalCall w r := by
  rw [customCall,Flow.Linear.store_bind,
    PromiseNative.returned (PromiseMethodComposition.callback_exact ..),externalCall]
  cases PromiseMethod.callback w ⟨1,PromiseMethod.value r⟩ (receiver r) with
  | none => rfl
  | some p => obtain ⟨result,t⟩ := p; cases result <;> rfl

def dispatch (f : File) (j : Job) : Code World Unit :=
  if f.exotic then
    match j with
    | (.reaction _ (.thenPair .absent .absent),r) => customCall r
    | _ => .blocked "unexpected external job"
  else PromiseMethodComposition.handle j

theorem dispatch_eq (f : File) (j : Job) (s : World) :
    store (dispatch f j) s = handle f s j := by
  unfold dispatch handle
  cases f.exotic with
  | false => exact PromiseNative.changed (PromiseMethodComposition.handle_exact s j)
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    obtain ⟨tag,r⟩ := j
    cases tag with
    | reaction _ l =>
      cases l with
      | thenPair a b => cases a <;> cases b <;> first | rfl | exact custom_eq _ _
      | _ => rfl
    | _ => rfl

def processor (f : File) (_ : Ready) : LinearJobs.Processor World Job where
  fifo := f.engine
  handle := dispatch f
  job j s t := by rw [← Flow.Linear.runs_iff,Flow.Linear.store_iff,dispatch_eq]; rfl

end JsProof.Test262.AsyncPromiseCapabilityComposition
