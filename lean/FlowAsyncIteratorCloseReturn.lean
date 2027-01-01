import FlowAsyncIteratorCloseLaunch
import Test262AsyncIteratorCloseReturn

/-! Return calls can submit an adapter request, enqueue an already
settled result, or leave a pending subscription. None of those actions
publishes the original error until the close reaction runs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorCloseComposition
open AsyncIteratorClose
open Flow.Linear (effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test modify_eq require store_require)
open AsyncIteratorReject.Assertion (Constructor)
open FromSyncComposition (settle on allocate settledOn submitTo)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (root source)
open Assignment.Closing (returnKey)
open Keyed.Constructor (doneKey valueKey)
open AsyncIteratorCopy (Item)
open GeneratorMeta (V)

def submitReturn (dst : Nat) (pending : Constructor) (m : AsyncFromSync.Method) : Action :=
  submitTo leaveRequest (leaving m) dst (.step (.closed pending))

theorem submitReturn_eq (s : World) (dst : Nat) (pending : Constructor)
    (m : AsyncFromSync.Method) :
    store (submitReturn dst pending m) s = awaitSync s dst pending m :=
  FromSyncComposition.submitTo_eq _ _ _ _ _

def custom (dst : Nat) (a : Active) (err : Constructor) : Exit → Action
  | .ordinary =>
    let (id,h) := a.heap.allocate doneObject
    .read fun s =>
      .write (replace s {s.extra.state with current := some {a with heap := h}}) <|
        fetch (readReturn h id) (submitReturn dst err)
  | .resolved =>
    let (id,h) := a.heap.allocate doneObject
    .read fun s =>
      .write (replace s {s.extra.state with current := some {a with heap := h}}) <|
        ready (result id) dst (.closed err)
  | .rejected r => .read fun s => ready (r.failure s.tasks.fresh) dst (.closed err)
  | .waiting =>
    allocate.bind fun src => .read fun s =>
      .write (replace s {s.extra.state with pending := some src}) <|
        on src dst (.step (.closed err))

theorem custom_eq (s : World) (dst : Nat) (a : Active) (err : Constructor) (e : Exit) :
    store (custom dst a err e) s = customExit s dst a err e := by
  cases e with
  | ordinary =>
    rw [custom,customExit]
    generalize a.heap.allocate doneObject = obj
    obtain ⟨id,h⟩ := obj
    dsimp only
    rw [store_read,store_write,store_fetch]
    cases readReturn h id with
    | none => rfl
    | some => exact submitReturn_eq _ _ _ _
  | resolved | rejected => exact ready_eq _ _ _ _
  | waiting =>
    rw [custom,store_bind,FromSyncComposition.allocate_eq]
    exact FromAssertionComposition.wait_eq _ _ _ _

theorem waiting (s : World) (dst : Nat) (a : Active) (err : Constructor) :
    ∃ t, Flow.Runs Flow.Linear.machine (custom dst a err .waiting) s () t ∧
      t.tasks.queue = s.tasks.queue ∧ t.extra.state.pending = some s.tasks.fresh ∧
      t.tasks.lookup s.tasks.fresh =
        some (.pending [.client s.tasks.fresh dst (.step (.closed err))]) := by
  obtain ⟨t,ok,extra⟩ := waiting_return s dst a err
  exact ⟨t,Flow.Linear.store_iff.mpr ((custom_eq _ _ _ _ _).trans ok),extra⟩

def preserve (dst : Nat) (original : Async.Value) (_inner : Async.Outcome) : Action :=
  .read fun s => .write (replace s {s.extra.state with resumed := true})
    (settle dst (.rejected original))

theorem preserve_eq (s : World) (dst : Nat) (err : Async.Value) (inner : Async.Outcome) :
    store (preserve dst err inner) s = resumeThrow s dst err inner :=
  FromSyncComposition.settle_eq _ _ _

theorem preserved {s t : World} {dst reason inner ks}
    (pending : s.tasks.lookup dst = some (.pending ks))
    (done : Flow.Runs Flow.Linear.machine (preserve dst reason inner) s () t) :
    t.tasks.lookup dst = some (.settled (.rejected reason)) ∧ t.extra.state.resumed = true ∧
    t.tasks.queue = s.tasks.queue ++ Async.jobs ks (.rejected reason) :=
  keeps_payload pending ((preserve_eq _ _ _ _).symm.trans (Flow.Linear.store_iff.mp done))

end JsProof.Test262.AsyncIteratorCloseComposition
