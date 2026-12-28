import Test262DescriptorMirrorCollect

/-! The initial result identity is reserved before the walk. Each
present input key yields a new descriptor object. No call or property
definition is performed on the input. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorMirror
open Objects
open DescriptorScripts (attributes normalObject)

variable {S : Type}

def copy (h : Heap S) (o : Object) : Option (ObjectId × Heap S) := do
  let (i,first) := h.allocate normalObject
  let (rows,t) ← gather o first o.ownKeys
  return (i,t.setNode i (image rows))

def Assembled (h : Heap S) (o : Object) (i : ObjectId) (out : Heap S) : Prop :=
  i = (h.allocate normalObject).1 ∧
  ∃ rows t, Captured o (h.allocate normalObject).2 o.ownKeys rows t ∧
    out = t.setNode i (image rows)

variable {h out : Heap S} {o : Object} {i : ObjectId}

theorem copy_iff : copy h o = some (i,out) ↔ Assembled h o i out := by
  unfold copy
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,ran,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact ⟨rfl,_,_,capture_iff.mp ran,rfl⟩
  · rintro ⟨rfl,_,_,built,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨_,capture_iff.mpr built,rfl⟩

theorem copy_total (h : Heap S) (o : Object) : ∃ i out, copy h o = some (i,out) := by
  obtain ⟨_,_,captured⟩ := total (source := o) (ks := o.ownKeys)
    (h.allocate normalObject).2 (fun _ mem => mem)
  exact ⟨_,_,copy_iff.mpr ⟨rfl,_,_,captured,rfl⟩⟩

theorem Assembled.frame (ok : Assembled h o i out) :
    h.node i = none ∧ out.extra = h.extra ∧
      ∀ j p, h.node j = some p → out.node j = some p := by
  obtain ⟨rfl,_,_,built,rfl⟩ := ok
  refine ⟨Heap.allocate_fresh h normalObject,built.frame.1,?_⟩
  intro j p node
  have ne : j ≠ (h.allocate normalObject).1 := by
    rintro rfl
    rw [Heap.allocate_fresh] at node
    cases node
  exact (Heap.node_setNode_other _ ne _).trans
    (built.frame.2 _ _ (Heap.allocate_preserves node _))

theorem Assembled.result (ok : Assembled h o i out) :
    ∃ obj, out.node i = some obj ∧ obj.prototype = some DescriptorScripts.root ∧
      obj.creationOrder = o.ownKeys ∧
      ∀ k d, o.own k = some d →
        ∃ j, j ≠ i ∧ obj.own k = some (.fresh (.object j)) ∧
          out.node j = some (attributes d) ∧ h.node j = none := by
  obtain ⟨rfl,rows,t,built,rfl⟩ := ok
  have reserved := Heap.node_allocate h normalObject
  have fixed := built.frame.2 _ _ reserved
  refine ⟨_,Heap.node_setNode fixed _,rfl,built.order,?_⟩
  intro k d own
  have member := (o.mem_ownKeys k).mpr (by rw [own];rfl)
  obtain ⟨j,field,found,fresh⟩ := built.lookup member own
  have ne : j ≠ (h.allocate normalObject).1 := by
    rintro rfl
    rw [reserved] at fresh
    cases fresh
  refine ⟨j,ne,field,(Heap.node_setNode_other _ ne _).trans found,?_⟩
  cases hit : h.node j with
  | none => rfl
  | some value =>
    have bad := fresh.symm.trans (Heap.allocate_preserves hit normalObject)
    cases bad

end JsProof.Test262.DescriptorMirror
