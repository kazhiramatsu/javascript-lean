import FlowClassIndexedCursor
import FlowClassIteratorExtra
import ObjectIteratorIndexedView

/-! A view iterator uses witness length and direct cell reads, while
sharing allocation with ordinary array iterators. Result creation
chooses no additional cells before or after the exact result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedIteration
open Objects (ObjectId Heap)
open Objects.Iteration
open Objects.Iteration.Indexed (Layout Cells World Answer)
open Objects.TypedArrays (Witness)
open Linear (Code machine effect sequence fetch)
variable {S : Type} {p : Layout} {w t : World S} {wt : Witness} {cells : Cells} {i : ObjectId}

def publish (p : Layout) (v : Objects.Value) (done : Bool) : Code (World S) ObjectId :=
  IndexedLoop.storage.embed (ResultAllocation.make {} p.object v done)

theorem publish_eq (p v done) (w : World S) :
    effect (publish p v done) w = some (Indexed.emit p w v done) := by
  rw [publish,Linear.Cell.embedded]
  have ran := ResultAllocation.exact_iff.mpr
    (show Objects.IteratorResult.create w.heap p.object v done =
      ((Objects.IteratorResult.create w.heap p.object v done).1,
       (Objects.IteratorResult.create w.heap p.object v done).2) from rfl)
  dsimp only [IndexedLoop.storage]
  rw [Linear.runs_iff.mp ran]
  rfl

def pick (p : Layout) (cells : Cells) (n : Nat) : Indexed.Kind → Code (World S) Objects.Value
  | .key => .done (Indexed.number n)
  | .value => fetch (cells n) .done
  | .entry => fetch (cells n) fun v => Linear.emit (Indexed.pack p n v)

theorem pick_eq (p : Layout) (wt : Witness) (cells : Cells) (n k) (w : World S) :
    effect (pick p cells n k) w =
      Indexed.select (Indexed.fromView p wt cells) wt.id n w k := by
  cases k with
  | key => rfl
  | value | entry =>
    rw [pick,Linear.lookup,Indexed.select]
    dsimp only [Indexed.fromView]
    rw [ite_eq_left rfl]
    cases cells n <;> rfl

end JsProof.Flow.TypedIteration
