import FlowAsyncIteratorRejectSelect
import FlowAsyncFromAssertJobs
import Test262AsyncIteratorRejectDispatch

/-! Generator failures wait for the first result. Earlier failures are
published immediately, before an observer can inspect the result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorRejectComposition
open AsyncIteratorReject
open Flow.Linear (effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test modify_eq require store_require)
abbrev Action := Flow.Linear.Code World Unit
open FromSyncComposition (settle on allocate submit)

def request (subject : Nat) (isAsync : Bool) : Action :=
  if isAsync then
    allocate.bind fun id => fetch (asyncRequest id) fun out =>
      (settle id out).bind fun _ => on id subject (.step true)
  else
    fetch syncRequest fun step =>
      (submit ⟨.next,none⟩ step).bind fun id => on id subject (.step false)

theorem request_eq (subject : Nat) (isAsync : Bool) (s : World) :
    store (request subject isAsync) s = first s subject isAsync := by
  cases isAsync with
  | true =>
    rw [request,first,ite_eq_left rfl,ite_eq_left rfl]
    dsimp only [Assertion.allocate]
    rw [store_bind,FromSyncComposition.allocate_eq]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_fetch]
    cases asyncRequest s.tasks.fresh with
    | none => rfl
    | some r =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [store_then,FromSyncComposition.settle_eq]
      generalize AsyncFromSync.Machine.settle _ _ _ = result
      cases result with
      | none => rfl
      | some => exact FromAssertionComposition.wait_eq _ _ _ _
  | false =>
    rw [request,first,ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,store_fetch]
    cases syncRequest with
    | none => rfl
    | some step =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [store_bind,FromSyncComposition.submit_eq]
      cases s.submit ⟨.next,none⟩ step with
      | none => rfl
      | some => exact FromAssertionComposition.wait_eq _ _ _ _

def deliver (subject : Nat) (cause : Origin) : Action :=
  match cause with
  | .generator a => request subject a
  | other => settle subject (other.error.failure subject)

def launch (id : Nat) (x : Subject) : Action :=
  (Flow.Linear.isolate () (locate x)).bind fun pair => .read fun s =>
    .write {s with extra := {s.extra with state := s.extra.state ++ [(id,pair.1)]}}
      (deliver id pair.1)

theorem launch_eq (s : World) (id : Nat) (x : Subject) :
    store (launch id x) s = AsyncIteratorReject.launch s id x := by
  rw [launch,store_bind,Flow.Linear.isolate_eq,Flow.Linear.Query.result,locate_eq,
    AsyncIteratorReject.launch]
  cases x.locate with
  | none => rfl
  | some r =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
    rw [store_read,store_write]
    cases r with
    | generator => exact request_eq _ _ _
    | _ => exact FromSyncComposition.settle_eq _ _ _

theorem immediate {s t : World} {id x js}
    (pending : s.tasks.lookup id = some (.pending js))
    (run : Flow.Runs Flow.Linear.machine (launch id x) s () t)
    (early : ∀ a, Flow.Linear.Query.eval (locate x) ≠ some (.generator a)) :
    ∃ cause, Flow.Linear.Query.eval (locate x) = some cause ∧
      t.tasks.lookup id = some (.settled (cause.error.failure id)) ∧
      t.extra.state = s.extra.state ++ [(id,cause)] := by
  rw [locate_eq] at early ⊢
  exact AsyncIteratorReject.immediate pending
    ((launch_eq _ _ _).symm.trans (Flow.Linear.store_iff.mp run)) early

end JsProof.Test262.AsyncIteratorRejectComposition
