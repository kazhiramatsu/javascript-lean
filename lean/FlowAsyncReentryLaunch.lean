import FlowAsyncReentryResume

/-!
Launch starts the body and queues the reentrant request before the
first suspension. The non-async client inspects the promise object
synchronously and installs no observer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReentryComposition
open AsyncReentry
open AsyncGeneratorQueue (Step Continuation Response beginRequest)
open Values (Datum Text)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def beginEmpty (req : AsyncGeneratorQueue.Request) (heap : GeneratorMeta.Store) : Emit :=
  let a : Actor := {phase := .draining,queue := ({} : AsyncGeneratorRequests.Buffer).push 0,heap}
  (suspendOrReply a 1 0 (beginRequest 0 (.start .empty) req)).bind
    fun out => .done (out.1,.alloc :: out.2)

theorem beginEmpty_eq (req heap w) :
    effect (beginEmpty req heap) w = (firstRequest req heap).map (fun x => (x,w)) := by
  unfold beginEmpty firstRequest
  dsimp only
  rw [Flow.Linear.sequence,reply_eq]
  rcases finish _ _ _ _ with _|⟨_,_⟩ <;> rfl

def launch : Client → Emit
  | .one m inspect =>
    (beginEmpty m.request {extra := ()}).bind fun out =>
      if inspect then
        let dst := if out.1.phase = .completed then 1 else 2
        .done (out.1,out.2 ++ watch 0 dst (.inspect dst))
      else .done (initialInstance out.1,out.2)
  | .message text =>
    (beginEmpty (.raise (.fresh false)) (errorHeap text)).bind fun out =>
      .done (initialInstance out.1,out.2 ++ watch 0 1 (.inspect 1))
  | .nested v i .. =>
    match beginRequest 0 (.start (.one v .propagate)) .next with
    | ⟨.pause (.scalar val) k,none⟩ =>
      let (a,ops,fresh) := enters i
      .done (a,[.alloc,.alloc] ++ ops ++ waitOps fresh 0 val k ++
        protect 0 (fresh+1) (.first (fresh+1)) false)
    | _ => .blocked "body did not pause at yield"

theorem launch_eq (p w) : effect (launch p) w = (start p).map (fun x => (x,w)) := by
  cases p with
  | one m inspect =>
    rw [launch,Flow.Linear.sequence,beginEmpty_eq,start,onEmpty]
    rcases firstRequest _ _ with _|⟨_,_⟩ <;> cases inspect <;> rfl
  | message =>
    rw [launch,Flow.Linear.sequence,beginEmpty_eq,start,onThrow]
    rcases firstRequest _ _ with _|⟨_,_⟩ <;> rfl
  | nested _ i _ _ _ => cases i <;> rfl

theorem interrupted (v i tail fst lst w) :
    ∃ a ops, Runs machine (launch (.nested v i tail fst lst)) w (a,ops) w ∧
      a.phase = .executing ∧ a.queue.pending = [0,1] ∧ a.queue.delivered = [] ∧
      a.order = 0 ∧ a.checks = [] ∧ a.reports = [] := by
  obtain ⟨a,ops,body,rest⟩ := queued_before_yield v i
  refine ⟨a,ops,Flow.Linear.runs_iff.mpr ?_,rest⟩
  rw [launch_eq,start,body]
  rfl

end JsProof.Test262.AsyncReentryComposition
