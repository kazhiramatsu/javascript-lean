import FlowAsyncIteratorThenableCall
import FlowAsyncFromAssertJobs
import Test262AsyncIteratorThenableBridge

/-! Array-like reads await the value directly. An iterator request
instead inserts a wrapper continuation and subscribes to its output. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorThenableComposition
open AsyncIteratorThenable hiding store
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Objects Iteration
open GeneratorMeta (V)
open AsyncFromSync (Payload)
open Assign (lengthKey indexKey)
open IteratorCells.Id (source)
open Assignment.Closing (returnKey)

def submit (subject : Nat) (a : Active) (x : V) : Command :=
  .read fun s => insist s.active.isNone <| allocate.bind fun id => .read fun t =>
    .write {t with active := some id,log := s.log ++ [.submit id AsyncIteratorCopy.request,
      .operation (.call AsyncIteratorCopy.request),.operation .readDone,.operation .readValue]} <|
      (resolve a x).bind fun src =>
        (on src id (.step .unwrap)).bind fun _ => on id subject (.step .next)

theorem submit_eq (s : World) (subject : Nat) (a : Active) (x : V) :
    store (submit subject a x) s = AsyncIteratorThenable.submit s subject a x := by
  rw [submit,store_read,store_test,AsyncIteratorThenable.submit]
  apply continue_eq; intro
  rw [store_bind,FromSyncComposition.allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind,AsyncIteratorReject.Assertion.allocate]
  rw [store_read,store_write]
  apply store_on (resolve_eq _ _ _)
  intro src t
  exact store_after (FromAssertionComposition.wait_eq _ _ _ _)
    (fun _ => FromAssertionComposition.wait_eq _ _ _ _)

def launch (subject : Nat) (r : Request) : Command :=
  fetch (setup r) fun initial =>
    fetch (first initial) fun (x,a) =>
      .read fun s => .write (AsyncIteratorThenable.store s a) <|
        match a.route with
        | .element _ => (resolve a x).bind fun src => on src subject (.step .element)
        | _ => submit subject a x

theorem launch_eq (s : World) (subject : Nat) (r : Request) :
    store (launch subject r) s = AsyncIteratorThenable.launch s subject r := by
  rw [launch,AsyncIteratorThenable.launch]
  apply store_lookup; intro initial
  apply store_lookup; rintro ⟨x,a⟩
  rw [store_read,store_write]
  dsimp only
  cases a.route with
  | element =>
    dsimp only
    apply store_on (resolve_eq _ _ _)
    intro src t
    exact FromAssertionComposition.wait_eq _ _ _ _
  | _ => exact submit_eq _ _ _ _

end JsProof.Test262.AsyncIteratorThenableComposition
