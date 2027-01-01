import FlowAsyncIteratorTwinLaunch
import Test262AsyncIteratorTwinClose

/-! The first lane copies its elements. The other lane invokes the
throwing mapper and begins asynchronous cleanup. The original reason
travels in the listener, independently of the close result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorTwinComposition
open AsyncIteratorTwin hiding store
open AsyncIteratorClose (leaveRequest leaving)
open AsyncIteratorCopy (Cell)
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

def finishLane (side : Which) (a : Lane) (k : Nat) : Action :=
  fetch (ArrayFrom.arrayLength a.ready.heap a.ready.target k) fun
    | (.normal (),h) => fetch (Indexed.read h a.ready.target (key "then")) fun
      | .primitive .undef => .read fun s =>
        .write (AsyncIteratorTwin.store s side (a.withHeap h)) (settle a.dst (delivered side))
      | _ => .blocked "unexpected then"
    | _ => .blocked "length update"

theorem finishLane_eq (s : World) (side : Which) (a : Lane) (k : Nat) :
    store (finishLane side a k) s = finish s side a k := by
  rw [finishLane,AsyncIteratorTwin.finish]
  dsimp only
  apply store_lookup; rintro ⟨result,h⟩
  cases result with
  | normal u =>
    cases u
    apply store_lookup; intro x
    cases x with
    | primitive d =>
      cases d with
      | undef => exact FromSyncComposition.settle_eq _ _ _
      | _ => rfl
    | _ => rfl
  | _ => rfl

def copy (a : Lane) (k : Nat) (v : V) : Action :=
  fetch (ArrayFrom.arrayDefine a.ready.heap a.ready.target k v) fun
    | (.normal (),h) => next .first (a.withHeap h) (k+1)
    | _ => .blocked "element update"

theorem copy_eq (s : World) (a : Lane) (k : Nat) (v : V) :
    store (copy a k v) s = AsyncIteratorTwin.append s a k v := by
  rw [copy,AsyncIteratorTwin.append]
  dsimp only
  apply store_lookup; rintro ⟨result,h⟩
  cases result with
  | normal u => cases u; exact next_eq _ _ _ _
  | _ => rfl

def cleanup (a : Lane) (thrown : Async.Value) : Action :=
  match a.ready.route with
  | .sync i _ => fetch (Indexed.read a.ready.heap i returnKey) fun
    | .primitive .undef =>
      (FromSyncComposition.submit leaveRequest (leaving .absent)).bind fun id =>
        on id a.dst (.step (.closed thrown))
    | _ => .blocked "unexpected return"
  | _ => .blocked "expected sync route"

theorem cleanup_eq (s : World) (a : Lane) (x : Async.Value) :
    store (cleanup a x) s = leave s a x := by
  rw [cleanup,AsyncIteratorTwin.leave]
  cases a.ready.route with
  | sync =>
    apply store_lookup; intro v
    cases v with
    | primitive d =>
      cases d with
      | undef =>
        apply store_on (FromSyncComposition.submit_eq _ _ _); intro
        intro; exact FromAssertionComposition.wait_eq _ _ _ _
      | _ => rfl
    | _ => rfl
  | _ => rfl

def fail (a : Lane) (k : Nat) (v : V) : Action :=
  .read fun s => insist (!(pool s).closing && (pool s).calls.isEmpty) <|
    let (i,t) := a.ready.heap.allocate {prototype := some IteratorCells.Id.errorProto}
    let h := {t with extra := {t.extra with error := some i}}
    let u := AsyncIteratorTwin.store s .second (a.withHeap h)
    let p := pool u
    .write (update u {p with calls := p.calls ++ [[v,ArrayFrom.index k]],closing := true})
      (cleanup (a.withHeap h) (.testError i))

theorem fail_eq (s : World) (a : Lane) (k : Nat) (v : V) :
    store (fail a k v) s = throwing s a k v := by
  rw [fail,store_read,store_test,throwing]
  apply continue_eq; intro
  exact cleanup_eq _ _ _

end JsProof.Test262.AsyncIteratorTwinComposition
