import Test262PropertyHelper

/-!
An ordinary own-data writable trial depends only on writable.
Enumerable and configurable are preserved, including on the
restoration write. Every other heap node retains its identity and
contents throughout the trial.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Properties
open Objects

variable {S : Type} {h : Heap S} {i : ObjectId} {o : Object} {k : Key}
  {old trial : Objects.Value} {w e c : Bool}

theorem write_probe_frame (call : Calls S) (node : h.node i = some o)
    (own : o.own k = some (.data old w e c)) (different : old ≠ trial) :
    ∃ ready restored, WriteProbe call h i k old trial w ready ∧
      ready.node i = some restored ∧ restored.own k = some (.data old w e c) ∧
      (∀ j, j ≠ i → ready.node j = h.node j) ∧ ready.extra = h.extra := by
  cases w with
  | false =>
    have no : same old trial = false :=
      Bool.eq_false_iff.mpr (fun eq => different ((same_iff _ _).mp eq))
    exact ⟨h,o,⟨h,old,⟨_,.own node own,.readonly⟩,⟨_,.own node own,.data⟩,
      no,.inr ⟨rfl,rfl⟩⟩,node,own,fun _ _ => rfl,rfl⟩
  | true =>
    let entry := Descriptor.data trial true e c
    let changed := h.setNode i (o.put k entry)
    have next : changed.node i = some (o.put k entry) := Heap.node_setNode node _
    have hit := o.own_put k entry
    refine ⟨_,_,⟨changed,trial,⟨_,.own node own,.data (.replace node own)⟩,
      ⟨_,.own next hit,.data⟩,(same_iff _ _).mpr rfl,
      .inl ⟨rfl,⟨_,.own next hit,.data (.replace next hit)⟩⟩⟩,
      Heap.node_setNode next _,Object.own_put _ _ _,?_,rfl⟩
    intro j ne
    exact (Heap.node_setNode_other changed ne _).trans (Heap.node_setNode_other h ne _)

end JsProof.Test262.Properties
