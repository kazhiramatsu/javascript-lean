import Test262PropertyHelper
import ObjectDelete

/-! A propertyHelper.js data probe for a non-configurable, hidden own
data property of an ordinary object. Both the failed write and the
trial write followed by restoration leave all original attributes.
A later deletion is refused in both modes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.LockedData
open Objects Properties

variable {S : Type} {h : Heap S} {o : Object} {i : ObjectId}
  {k : Key} {old trial : Objects.Value} {w : Bool}

def Slot (h : Heap S) (i : ObjectId) (k : Key) (v : Objects.Value) (w : Bool) :=
  ∃ obj, h.node i = some obj ∧ obj.own k = some (.data v w false false)

structure Verified (call : Calls S) (h : Heap S) (i : ObjectId) (k : Key)
    (old trial : Objects.Value) (w : Bool) (restored : Heap S) : Prop where
  own : Slot h i k old w
  get : Get call h i k (.object i) 1 (.normal old,h)
  hidden : ¬ Enumerates h i k
  probe : WriteProbe call h i k old trial w restored
  retained : Slot restored i k old w
  deletion : Deletion.Removed restored i k (.normal false,restored)
  after : Get call restored i k (.object i) 1 (.normal old,restored)
  sloppy : (Deletion.remove restored i k).map (Deletion.enforce false) =
    some (.normal false,restored)
  strict : (Deletion.remove restored i k).map (Deletion.enforce true) =
    some (.typeError,restored)

theorem not_enumerated (slot : Slot h i k old w) : ¬ Enumerates h i k := by
  obtain ⟨obj,node,own⟩ := slot
  intro path
  cases path with
  | own found hit visible =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at hit
    cases hit
    cases visible
  | parent found missing =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at missing
    cases missing

theorem verify (call : Calls S) (slot : Slot h i k old w)
    (different : old ≠ trial) : ∃ t, Verified call h i k old trial w t := by
  obtain ⟨o,node,own⟩ := slot
  have probe : ∃ t, WriteProbe call h i k old trial w t ∧ Slot t i k old w := by
    cases w with
    | false =>
      have no : same old trial = false :=
        Bool.eq_false_iff.mpr (fun eq => different ((same_iff _ _).mp eq))
      exact ⟨h,⟨h,old,⟨_,.own node own,.readonly⟩,⟨_,.own node own,.data⟩,
        no,.inr ⟨rfl,rfl⟩⟩,o,node,own⟩
    | true =>
      let entry := Descriptor.data trial true false false
      let changed := h.setNode i (o.put k entry)
      have next : changed.node i = some (o.put k entry) := Heap.node_setNode node _
      have hit := o.own_put k entry
      exact ⟨_,⟨changed,trial,⟨_,.own node own,.data (.replace node own)⟩,
        ⟨_,.own next hit,.data⟩,(same_iff _ _).mpr rfl,
        .inl ⟨rfl,⟨_,.own next hit,.data (.replace next hit)⟩⟩⟩,
        _,Heap.node_setNode next _,Object.own_put _ _ _⟩
  obtain ⟨t,attempt,obj,found,hit⟩ := probe
  have present : Slot h i k old w := ⟨o,node,own⟩
  have status := Deletion.locked_status found hit rfl
  exact ⟨t,present,⟨_,.own node own,.data⟩,not_enumerated present,attempt,
    ⟨obj,found,hit⟩,.locked found hit rfl,⟨_,.own found hit,.data⟩,status.1,status.2⟩

end JsProof.Test262.LockedData
