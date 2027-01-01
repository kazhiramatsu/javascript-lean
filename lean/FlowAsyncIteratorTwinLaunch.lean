import FlowAsyncIteratorTwinTickets

/-! Both lanes submit their own iterator step. Inspection sees a pending
promise with an empty handler list while the returned promise object
still has the identity of this lane's allocation. -/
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

def next (side : Which) (a : Lane) (k : Nat) : Action :=
  .read fun s =>
    insist (decide (k < ArraySearch.limit ∧ a.waiting = none ∧ s.active = none)) <|
      match a.ready.route with
      | .sync i fn =>
        fetch (AsyncIteratorCopy.nextSync a.ready.heap i fn a.ready.promises) fun (done,x,h) =>
          .write (AsyncIteratorTwin.store s side (a.withHeap h)) <|
            (FromSyncComposition.submit request (AsyncIteratorCopy.plan x done)).bind fun id =>
              (save side id).bind fun _ => on id a.dst (.step (.answer side k))
      | _ => .blocked "expected sync input"

theorem next_eq (s : World) (side : Which) (a : Lane) (k : Nat) :
    store (next side a k) s = pull s side a k := by
  rw [next,store_read,store_test,AsyncIteratorTwin.pull]
  apply continue_eq; intro
  dsimp only
  cases a.ready.route with
  | sync i fn =>
    dsimp only
    apply store_lookup; rintro ⟨done,x,h⟩
    dsimp only
    rw [store_write]
    apply store_on (FromSyncComposition.submit_eq _ _ _); intro id t
    apply store_after (save_eq _ _ _); intro
    exact FromAssertionComposition.wait_eq _ _ _ _
  | _ => rfl

def look (side : Which) : Action :=
  .read fun s => fetch (slot s side) fun a =>
    let b := pool s
    fetch b.binding fun p => insist (decide (p = a.id)) <| fetch a.waiting fun _ =>
      match s.tasks.lookup a.dst with
      | some (.pending []) => fetch (examine b.heap (.object p)) fun _ =>
        .write (update s {b with observations := b.observations ++ [p]}) (.done ())
      | _ => .blocked "promise already observed"

theorem look_eq (s : World) (side : Which) :
    store (look side) s = inspect s side := by
  rw [look,store_read,inspect]
  apply store_lookup; intro a
  dsimp only
  apply store_lookup; intro p
  rw [store_test]
  apply continue_eq; intro
  apply store_lookup; intro
  cases s.tasks.lookup a.dst with
  | none => rfl
  | some x =>
    cases x with
    | pending rs =>
      cases rs with
      | nil => apply store_lookup; intro; rfl
      | cons => rfl
    | settled => rfl

def enter (side : Which) (dst : Nat) (items : List Nat) : Action :=
  .read fun s => insist (slot s side).isNone <|
    let (id,h) := (pool s).heap.allocate promise
    .write (update s {pool s with heap := h,binding := some id}) <|
      fetch (AsyncIteratorCopy.Input.array (items.map Cell.scalar) false).start fun r =>
        (next side ⟨id,dst,r,none⟩ 0).bind fun _ => look side

theorem enter_eq (side : Which) (s : World) (dst : Nat) (items : List Nat) :
    store (enter side dst items) s = launch side s dst items := by
  rw [enter,store_read,store_test,launch]
  apply continue_eq; intro
  dsimp only
  rw [store_write]
  apply store_lookup; intro
  apply store_after (next_eq _ _ _ _); intro
  exact look_eq _ _

end JsProof.Test262.AsyncIteratorTwinComposition
