import FlowAsyncFromAwait
import FlowAsyncFromAssertJobs
import Test262AsyncIteratorCloseRequest

/-! Native next returns an object through a promise. A synchronous
next reads done and value before submitting the wrapper to the adapter.
The two paths have different suspension points. -/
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

abbrev Action := Flow.Linear.Code World Unit

def ready (out : Async.Outcome) (dst : Nat) (k : Event) : Action :=
  settledOn out dst (.step k)

theorem ready_eq (s : World) (out : Async.Outcome) (dst : Nat) (k : Event) :
    store (ready out dst k) s = AsyncIteratorClose.ready s out dst k :=
  FromSyncComposition.settledOn_eq _ _ _ _

def wrap (dst : Nat) (x : Item) : Action :=
  submitTo AsyncIteratorCopy.request (AsyncIteratorCopy.plan x false) dst (.step .syncNext)

theorem wrap_eq (s : World) (dst : Nat) (x : Item) :
    store (wrap dst x) s = synchronous s dst x :=
  FromSyncComposition.submitTo_eq _ _ _ _ _

def native (h : Memory) (id : Nat) (asyncSource : Bool) (dst : Nat) : Action :=
  if asyncSource then ready (result id) dst (.asyncNext id)
  else
    match Indexed.read h id doneKey with
    | some (.primitive (.flag false)) =>
      fetch (Indexed.read h id valueKey) fun v =>
        fetch (AsyncIteratorCopy.convert [] v) (wrap dst)
    | _ => .blocked "expected nonterminal object"

theorem native_eq (s : World) (h : Memory) (id : Nat) (asyncSource : Bool) (dst : Nat) :
    store (native h id asyncSource dst) s = (do
      if asyncSource then AsyncIteratorClose.ready s (result id) dst (.asyncNext id)
      else
        let some (.primitive (.flag false)) := Indexed.read h id doneKey | none
        let v ← Indexed.read h id valueKey
        let item ← AsyncIteratorCopy.convert [] v
        synchronous s dst item) := by
  cases asyncSource with
  | true => exact ready_eq _ _ _ _
  | false =>
    rw [native,ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true]
    cases Indexed.read h id doneKey with
    | none => rfl
    | some v =>
      cases v with
      | primitive d =>
        cases d with
        | flag b =>
          cases b with
          | true => rfl
          | false =>
            dsimp only
            rw [store_fetch]
            cases Indexed.read h id valueKey with
            | none => rfl
            | some w =>
              dsimp only [Option.bind_eq_bind,Option.bind]
              rw [store_fetch]
              cases AsyncIteratorCopy.convert [] w with
              | none => rfl
              | some => exact wrap_eq _ _ _
        | _ => rfl
      | _ => rfl

end JsProof.Test262.AsyncIteratorCloseComposition
