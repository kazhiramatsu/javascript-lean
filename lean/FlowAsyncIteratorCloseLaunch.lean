import FlowAsyncIteratorCloseSubmit

/-! Reserve disjoint identities before reading the first element.
A second launch on this one-attempt state is blocked. -/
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

def deliver (dst : Nat) (a : Active) : Action :=
  match a.attempt.source with
  | .literal .. =>
    fetch (AsyncIteratorCopy.nextSync a.heap a.iterator a.fn a.promises) fun
      | (false,x,t) => .read fun s => .write (startCall s {a with heap := t}) (wrap dst x)
      | _ => .blocked "exhausted input"
  | .custom ch =>
    require (a.fn = nextMethod ∧ a.iterator = source) <|
      let (id,t) := IteratorResult.create a.heap root (ArrayFrom.index ch.value) false
      .read fun s => .write (startCall s {a with heap := t}) (native t id ch.asyncSource dst)

theorem deliver_eq (s : World) (dst : Nat) (a : Active) :
    store (deliver dst a) s = AsyncIteratorClose.submit s dst a := by
  rw [deliver,AsyncIteratorClose.submit]
  cases a.attempt.source with
  | literal =>
    dsimp only
    rw [store_fetch]
    rcases AsyncIteratorCopy.nextSync a.heap a.iterator a.fn a.promises with _|⟨done,x,t⟩
    · rfl
    cases done with
    | false => exact wrap_eq _ _ _
    | true => rfl
  | custom ch =>
    dsimp only
    rw [store_require]
    cases (guard (a.fn = nextMethod ∧ a.iterator = source) : Option Unit) with
    | none => rfl
    | some => exact native_eq _ _ _ _ _

def launch (dst : Nat) (a : Attempt) : Action :=
  .read fun s => insist (!s.extra.state.started) <|
    fetch (setup a) fun active => .write (disjoint s dst) (deliver dst active)

theorem launch_eq (s : World) (dst : Nat) (a : Attempt) :
    store (launch dst a) s = AsyncIteratorClose.launch s dst a := by
  rw [launch,store_read,store_test,store_fetch,AsyncIteratorClose.launch]
  cases s.extra.state.started with
  | true => rfl
  | false =>
    cases setup a with
    | none => rfl
    | some => exact deliver_eq _ _ _

theorem launched {s t : World} {dst : Nat} {a : Attempt}
    (h : Flow.Runs Flow.Linear.machine (launch dst a) s () t) : s.extra.state.started = false := by
  rw [Flow.Linear.store_iff,launch_eq,AsyncIteratorClose.launch] at h
  cases hit : s.extra.state.started with
  | true => rw [hit] at h; contradiction
  | false => rfl

end JsProof.Test262.AsyncIteratorCloseComposition
