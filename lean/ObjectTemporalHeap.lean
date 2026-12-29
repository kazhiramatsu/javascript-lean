import ObjectPrototypeAllocation
import ObjectTemporalPayload

/-!
A family table is total on the live heap. Creating a Temporal object
therefore adds only a new leaf. The old table, all existing links and
acyclicity remain valid for the next allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.World
variable {S : Type} {w t : World S} {proto : Family → ObjectId}

structure Coherent (proto : Family → ObjectId) (w : World S) : Prop where
  linked : w.heap.Linked
  acyclic : w.heap.Acyclic
  intrinsic : ∀ f, w.heap.Valid (some (proto f))

theorem Coherent.push (old : Coherent proto w) {obj : Object}
    (parent : w.heap.Valid obj.prototype) (slot : Option Payload) : Coherent proto (w.push obj slot) :=
  ⟨old.linked.allocate parent,old.acyclic.allocate old.linked parent,
    fun f => (old.intrinsic f).after obj⟩

theorem Coherent.create (old : Coherent proto w) {v : Payload} {i : ObjectId}
    (made : w.create proto v = some (i,t)) : Coherent proto t := by
  rw [World.create] at made
  split at made
  · cases made
    exact old.push (old.intrinsic _) _
  · cases made

end JsProof.Objects.Temporal.World
