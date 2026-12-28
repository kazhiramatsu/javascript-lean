import Test262PropertyHelper

/-! A verifyProperty trial on a writable, non-enumerable and
non-configurable own data property of an ordinary object. The
temporary Set is observed and restored before delete is attempted. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PermanentData
open Objects
open JsProof.Test262.Properties (WriteProbe Enumerates same_iff delete)

variable {S : Type} {h t : Heap S} {i : ObjectId} {o : Object}
  {k : Key} {old : Objects.Value}

def descriptor (v : Objects.Value) := Descriptor.data v true false false

theorem hidden (node : h.node i = some o) (own : o.own k = some (descriptor old)) :
    ¬ Enumerates h i k := by
  intro path
  cases path with
  | own found hit visible =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at hit
    cases hit
    cases visible
  | parent found away =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at away
    cases away

structure Restored (h : Heap S) (i : ObjectId) (o : Object) (t : Heap S) : Prop where
  retained : ∃ restored, t.node i = some restored ∧ restored.prototype = o.prototype ∧
    restored.extensible = o.extensible ∧ restored.creationOrder = o.creationOrder ∧
    ∀ q, restored.own q = o.own q
  other : ∀ j, j ≠ i → t.node j = h.node j
  extra : t.extra = h.extra

structure Probed (call : Calls S) (h : Heap S) (i : ObjectId) (o : Object) (k : Key)
    (old trial : Objects.Value) (t : Heap S) : Prop where
  different : old ≠ trial
  inspected : Get call h i k (.object i) 1 (.normal old,h)
  omitted : ¬ Enumerates h i k
  written : WriteProbe call h i k old trial true t
  locked : delete t i k = some (.normal false,t)
  present : ∃ final, t.node i = some final ∧ final.own k = some (descriptor old)
  restored : Restored h i o t

theorem probed (call : Calls S) (node : h.node i = some o)
    (own : o.own k = some (descriptor old)) (distinct : old ≠ trial) :
    ∃ t, Probed call h i o k old trial t := by
  let once := o.put k (descriptor trial)
  let final := once.put k (descriptor old)
  let changed := h.setNode i once
  let t := changed.setNode i final
  have first : changed.node i = some once := Heap.node_setNode node _
  have hit : once.own k = some (descriptor trial) := Object.own_put ..
  have last : t.node i = some final := Heap.node_setNode first _
  have again : final.own k = some (descriptor old) := Object.own_put ..
  have write : WriteProbe call h i k old trial true t :=
    ⟨changed,trial,⟨_,.own node own,.data (.replace node own)⟩,⟨_,.own first hit,.data⟩,
      (same_iff _ _).mpr rfl,.inl ⟨rfl,⟨_,.own first hit,.data (.replace first hit)⟩⟩⟩
  refine ⟨t,distinct,⟨_,.own node own,.data⟩,hidden node own,write,?_,
    ⟨final,last,again⟩,⟨⟨final,last,rfl,rfl,?_,?_⟩,?_,rfl⟩⟩
  · rw [delete,last]
    simp only [again]
    rfl
  · unfold final
    rw [Object.creationOrder_put,hit]
    change once.creationOrder = _
    unfold once
    rw [Object.creationOrder_put,own]
    rfl
  · intro q
    by_cases equal : q = k
    · rw [equal,again,own]
    · exact (Object.own_put_other once equal _).trans (Object.own_put_other o equal _)
  · intro j ne
    exact (Heap.node_setNode_other changed ne final).trans (Heap.node_setNode_other h ne once)

end JsProof.Test262.PermanentData
