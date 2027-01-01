import FlowAsyncFromAssertJobs
import FlowAsyncFromObserve
import Test262AsyncIteratorConstructFinish

/-! Exhaustion is recorded before exposing final length or failing its
setter. An error object is checked against the heap before rejection.
A successful publication cannot mask a bad operation in the active heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorConstructComposition
open AsyncIteratorConstruct hiding store settle
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (key)

abbrev Action := Flow.Linear.Code World Unit

def publish (dst : Nat) (out : Async.Outcome) : Action :=
  (settle dst out).bind fun _ => .read fun s =>
    insist (!s.extra.state.current.any (fun a => a.heap.extra.bad)) (.done ())

theorem publish_eq (s : World) (dst : Nat) (out : Async.Outcome) :
    store (publish dst out) s = AsyncIteratorConstruct.settle s dst out := by
  rw [publish,AsyncIteratorConstruct.settle]
  apply store_after (FromSyncComposition.settle_eq _ _ _); intro
  rw [store_read,store_test]
  rfl

def finish (a : Active) (dst k : Nat) : Action :=
  fetch (a.builder.finish a.heap a.target k) fun (status,h) => .read fun s =>
    .write (complete s a h) <| match status with
    | .normal () =>
      fetch (Indexed.read h a.target (key "then")) fun
      | .primitive .undef => publish dst (delivered dst)
      | _ => .blocked "unexpected then"
    | .typeError => publish dst (failed dst)
    | .throwValue (.object i) =>
      require (h.extra.error = some i) (publish dst (.rejected (.testError i)))
    | _ => .blocked "unexpected exception"

theorem finish_eq (s : World) (a : Active) (dst k : Nat) :
    store (finish a dst k) s = AsyncIteratorConstruct.finish s a dst k := by
  rw [finish,AsyncIteratorConstruct.finish]
  apply store_lookup; rintro ⟨status,h⟩
  rw [store_read,store_write]
  dsimp only
  cases status with
  | normal =>
    dsimp only
    apply store_lookup; intro v
    cases v with
    | primitive d =>
      cases d with
      | undef => exact publish_eq _ _ _
      | _ => rfl
    | _ => rfl
  | typeError => exact publish_eq _ _ _
  | throwValue v =>
    cases v with
    | object =>
      dsimp only
      rw [store_require,publish_eq]
    | _ => rfl

def ready (dst : Nat) (e : Event) (out : Async.Outcome) : Action :=
  FromSyncComposition.settledOn out dst (.step e)

def submit (dst : Nat) (e : Event) (q : AsyncFromSync.Request) (op : AsyncFromSync.Step) : Action :=
  FromSyncComposition.submitTo q op dst (.step e)

theorem ready_eq (s : World) (dst : Nat) (e : Event) (out : Async.Outcome) :
    store (ready dst e out) s = AsyncIteratorConstruct.ready s dst e out :=
  FromSyncComposition.settledOn_eq _ _ _ _

theorem submit_eq (s : World) (dst : Nat) (e : Event)
    (q : AsyncFromSync.Request) (op : AsyncFromSync.Step) :
    store (submit dst e q op) s = AsyncIteratorConstruct.submit s dst e q op :=
  FromSyncComposition.submitTo_eq ..

end JsProof.Test262.AsyncIteratorConstructComposition
