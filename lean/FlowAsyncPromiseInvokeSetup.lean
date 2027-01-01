import FlowAsyncPromiseInvokeStart
import FlowAsyncLedgerBatch
import Test262AsyncPromiseInvokeQueue

/-!
Reserve the result and the observer slots. Reject before installing
the observer. The transient unhandled entry disappears on subscription,
when the observer job is enqueued.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInvokeComposition
open AsyncPromiseInvoke
open AsyncPromiseIter (Event Ledger Batch)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)
open Flow.Linear.Record (notes record notes_eq record_eq)

open AsyncLedger (allocate connect settle batch)

def chain : Route → Bool
  | .inlineReport => false
  | .chain => true

theorem reserve_eq (route : Route) :
    store (allocate (chain route)) {} = some route.initial := by cases route <;> rfl

theorem subscribe_eq (route : Route) (s : Ledger) :
    store (connect (chain route)) s = route.subscribe s := by
  rw [AsyncLedger.connect_eq]
  cases route <;> rfl

def send (route : Route) (payload : Async.Value) : AsyncLedger.Step Unit :=
  (settle 0 (.rejected payload)).bind fun _ => connect (chain route)

theorem send_eq (route : Route) (payload : Async.Value) :
    (store (send route payload) route.initial).map (fun s => Batch.mk s [] none none []) =
      route.start payload := by
  rw [send,Flow.Linear.store_then,AsyncLedger.settle_eq,Route.start,Route.rejected]
  cases route.initial.settle 0 (.rejected payload) with
  | none => rfl
  | some s =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [subscribe_eq]
    cases route.subscribe s <;> rfl

theorem before_subscription (route : Route) (reason : Reason) :
    ∃ s, Flow.Runs machine (settle 0 (.rejected reason.value)) route.initial () s ∧
      s.lookup 0 = some (.settled (.rejected reason.value)) ∧ s.queue = [] ∧
      s.unhandled = [0] ∧ Flow.Runs machine (connect (chain route)) s ()
        (route.waiting (.rejected reason.value)).ledger := by
  obtain ⟨s,reject,slot,idle,pending,subscribe⟩ := rejected_before_then route reason
  refine ⟨s,Flow.Linear.store_iff.mpr ?_,slot,idle,pending,Flow.Linear.store_iff.mpr ?_⟩
  · rw [AsyncLedger.settle_eq]; exact reject
  · rwa [subscribe_eq]

def initial : Batch := {ledger := {}}

def prepare (f : File) : Code Batch Failure :=
  (batch.lift id (allocate (chain f.route))).bind fun _ =>
    (capture f).bind fun failed =>
      (batch.lift id (send f.route failed.reason.value)).bind fun _ => .done failed

theorem prepare_eq (f : File) :
    effect (prepare f) initial =
      (firstFailure f.operation f.invocation f.input >>= fun failed =>
        (f.route.start failed.reason.value).map (Prod.mk failed)) := by
  rw [prepare,Flow.Linear.sequence,Flow.Linear.lift_eq,Flow.Linear.store_effect]
  have h : batch.view initial = {} := rfl
  rw [h,reserve_eq]
  dsimp only [Option.bind_eq_bind,Option.map,Option.bind]
  rw [Flow.Linear.sequence,capture_eq]
  cases firstFailure f.operation f.invocation f.input with
  | none => rfl
  | some bad =>
    dsimp only [Option.bind_eq_bind,Option.map,Option.bind]
    rw [Flow.Linear.sequence,Flow.Linear.lift_eq,batch.read_put,
      Flow.Linear.store_effect,← send_eq]
    cases store (send f.route bad.reason.value) f.route.initial <;> rfl

end JsProof.Test262.AsyncPromiseInvokeComposition
