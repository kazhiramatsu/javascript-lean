import FlowAsyncIteratorCloseEvent
import Test262AsyncIteratorWaitJobs

/-! A pending return has an independent private promise. Releasing it
must enqueue its reactions before wiring the saved rejection assertion.
Both promises have to remain pending at the release point. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorWaitComposition
open AsyncIteratorWait
open AsyncIteratorClose (World Event Attempt)
open AsyncIteratorCloseComposition (Action ready launch react)
open AsyncIteratorReject.Assertion (Case)
open AsyncIteratorReject.Assertion (Constructor unit)
open Flow.Linear (store store_bind store_fetch store_then store_require
  store_read store_write store_test fetch require insist)
open FromSyncComposition (allocate on attach settle)

def wire (p : AsyncIteratorWait.Program) : Action :=
  allocate.bind fun id =>
    FromAssertionComposition.watch main id subject ⟨p.attempt,p.expected,.saved⟩ []

theorem wire_eq (p : AsyncIteratorWait.Program) (s : World) :
    store (wire p) s = watch s p.expected := by
  rw [wire,store_bind,FromSyncComposition.allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [FromAssertionComposition.watch_eq]
  rfl

def release (p : AsyncIteratorWait.Program) : Action :=
  .read fun s => fetch (gate s) fun slot =>
    (settle slot (.fulfilled (.object 4096))).bind fun _ => wire p

theorem release_eq (p : AsyncIteratorWait.Program) (s : World) :
    store (release p) s = AsyncIteratorWait.release s p.expected := by
  rw [release,store_read,store_fetch,AsyncIteratorWait.release]
  cases gate s with
  | none => rfl
  | some slot =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_then,FromSyncComposition.settle_eq]
    cases s.settle slot (.fulfilled (.object 4096)) with
    | none => rfl
    | some => exact wire_eq _ _

theorem delayed {p : AsyncIteratorWait.Program} {s t : World}
    (done : Flow.Runs Flow.Linear.machine (release p) s () t) :
    ∃ slot ks, ∃ u : World,
      s.extra.state.pending = some slot ∧ s.extra.state.notified = false ∧
      s.extra.state.resumed = false ∧ slot < s.tasks.fresh ∧
      (∃ subs, s.tasks.lookup subject = some (.pending subs)) ∧
      s.tasks.lookup slot = some (.pending ks) ∧
      u.tasks.queue = s.tasks.queue ++ Async.jobs ks (.fulfilled (.object 4096)) ∧
      Flow.Runs Flow.Linear.machine (wire p) u () t := by
  obtain ⟨slot,ks,u,gated,waiting,queued,resume⟩ :=
    queues_release ((release_eq p s).symm.trans (Flow.Linear.store_iff.mp done))
  obtain ⟨saved,mark,close,allocated,outer,_⟩ := checkpoint gated
  exact ⟨slot,ks,u,saved,mark,close,allocated,outer,waiting,queued,
    Flow.Linear.store_iff.mpr ((wire_eq p u).trans resume)⟩

end JsProof.Test262.AsyncIteratorWaitComposition
