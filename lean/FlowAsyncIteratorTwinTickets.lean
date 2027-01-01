import FlowAsyncFromAssertJobs
import FlowLinearOptional
import FlowLinearChange
import Test262AsyncIteratorTwinLaunch

/-! The outstanding request is parked in one of two slots. Release
requires a unique owner, clears only its slot, and restores that
request for the shared adapter's sole resume transition. -/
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

abbrev Action := Flow.Linear.Code World Unit

def save (side : Which) (id : Nat) : Action :=
  .read fun s => insist (decide (s.active = some id)) <|
    fetch (slot s side) fun a =>
      insist (decide (a.waiting = none)) <|
        let t := AsyncIteratorTwin.store {s with active := none} side {a with waiting := some id}
        insist (decide (owner t id = some side)) (.write t (.done ()))

theorem save_eq (s : World) (side : Which) (id : Nat) :
    store (save side id) s = park s side id := by
  rw [save,store_read,store_test,park]
  apply continue_eq; intro
  apply store_lookup; intro a
  rw [store_test]
  apply continue_eq; intro
  dsimp only
  rw [store_test]; rfl

def take (id : Nat) : Action :=
  .read fun s => insist s.active.isNone <|
    fetch (owner s id) fun side => fetch (slot s side) fun a =>
      insist (decide (a.waiting = some id))
        (.write (AsyncIteratorTwin.store {s with active := some id} side {a with waiting := none})
          (.done ()))

theorem take_eq (s : World) (id : Nat) :
    store (take id) s = release s id := by
  rw [take,store_read,store_test,release]
  apply continue_eq; intro
  apply store_lookup; intro
  apply store_lookup; intro
  rw [store_test]; rfl

def wake (id src : Nat) (w : AsyncFromSync.Wait) (tail : AsyncFromSync.Step)
    (out : Async.Outcome) : Action :=
  (take id).bind fun _ => (FromSyncComposition.resume id src w tail out).bind fun _ =>
    .read fun t => insist t.active.isNone (.done ())

theorem wake_eq (s : World) (id src : Nat) (w : AsyncFromSync.Wait) (tail : AsyncFromSync.Step)
    (out : Async.Outcome) : store (wake id src w tail out) s = resume s id src w tail out := by
  rw [wake,resume]
  apply store_after (take_eq _ _); intro
  apply store_after (FromSyncComposition.resume_eq _ _ _ _ _ _); intro
  rw [store_read,store_test]; rfl

theorem ownership {id src : Nat} {s t : World} {w : AsyncFromSync.Wait} {tail : AsyncFromSync.Step}
    {out : Async.Outcome} (ok : Flow.Runs Flow.Linear.machine (wake id src w tail out) s () t) :
    out = w.outcome src ∧ ∃ side a u, owner s id = some side ∧ slot s side = some a ∧
      a.waiting = some id ∧ slot u side = some {a with waiting := none} ∧
      (∀ j, j ≠ side → slot u j = slot s j) ∧ u.active = some id ∧ u.tasks = s.tasks ∧
      Flow.Runs Flow.Linear.machine (FromSyncComposition.resume id src w tail out) u () t := by
  rw [Flow.Linear.store_iff,wake_eq] at ok
  obtain ⟨u,taken,ran,h,queue,delivered⟩ := resumed ok
  obtain ⟨_,_,side,a,own,atSlot,pending,free,stable⟩ := released taken
  exact ⟨delivered,side,a,u,own,atSlot,pending,free,stable,h,queue,
    Flow.Linear.store_iff.mpr ((FromSyncComposition.resume_eq _ _ _ _ _ _).trans ran)⟩

end JsProof.Test262.AsyncIteratorTwinComposition
