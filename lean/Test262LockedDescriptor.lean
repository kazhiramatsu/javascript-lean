import ObjectLockedValue
import Test262DescriptorCopies

/-!
The guard inspects fields on the descriptor copy, never the original
property value. It must short circuit on missing descriptors and on
accessors without a writable field. A revisited fixed data property
has two distinct descriptor copies sharing precisely the same value.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.LockedDescriptor
open Objects
open Objects.LockedValue (Changes)
open DescriptorCopies (Saved field)
open DescriptorScripts (attributes)

def readonly (d : Descriptor) : Bool :=
  decide (field (attributes d) .configurable = some (.primitive (.flag false))) &&
  decide (field (attributes d) .writable = some (.primitive (.flag false)))

def guardValue (o : Object) (k : Key) := ((o.own k).map readonly).getD false

theorem fixed {o : Object} {k : Key} (ok : guardValue o k = true) :
    ∃ v e, o.own k = some (.data v false e false) := by
  unfold guardValue at ok
  cases hit : o.own k with
  | none => rw [hit] at ok; cases ok
  | some d =>
    rw [hit] at ok
    cases d with
    | accessor g s e c => cases c <;> cases ok
    | data v w e c =>
      cases w <;> cases c
      · exact ⟨v,e,rfl⟩
      all_goals cases ok

variable {S : Type} {h : Heap S} {i : ObjectId} {o t : Object} {k : Key}

def Reported (h : Heap S) (i : ObjectId) (k : Key) (o : Object) : Prop :=
  o.own k = none ∨ ∃ a, Saved h i k a ∧ readonly a.source = guardValue o k

theorem reported (node : h.node i = some o) (k : Key) : Reported h i k o := by
  cases seen : o.own k with
  | none => exact .inl seen
  | some d =>
    let x := attributes d
    refine .inr ⟨⟨d,(h.allocate x).1,(h.allocate x).2⟩,?_,?_⟩
    · exact ⟨o,node,seen,rfl,h.allocate_fresh x,h.node_allocate x,
        fun _ _ prior => Heap.allocate_preserves prior x⟩
    · rw [guardValue,seen]; rfl

def Rechecked (h : Heap S) (i : ObjectId) (k : Key) (t : Object) : Prop :=
  ∃ a b v e, Saved h i k a ∧ Saved (a.heap.setNode i t) i k b ∧ a.id ≠ b.id ∧
    b.heap.node a.id = some (attributes a.source) ∧ b.heap.node b.id = some (attributes b.source) ∧
    a.source = .data v false e false ∧ b.source = .data v false e false ∧
    field (attributes a.source) .value = some v ∧ field (attributes b.source) .value = some v

theorem rechecked (node : h.node i = some o) (active : guardValue o k = true)
    (effects : Changes o t) : Rechecked h i k t := by
  obtain ⟨x,e,own⟩ := fixed active
  have later := effects.protected_value own
  let d := Descriptor.data x false e false
  let bag := attributes d
  let first := h.allocate bag
  let step := first.2.setNode i t
  let second := step.allocate bag
  have target := Heap.allocate_preserves node bag
  have distinct : first.1 ≠ i := by
    intro eq
    have miss : h.node first.1 = none := h.allocate_fresh bag
    rw [eq,node] at miss
    cases miss
  have old : step.node first.1 = some bag := by
    unfold step
    rw [Heap.node_setNode_other _ distinct]
    exact h.node_allocate bag
  have separate : first.1 ≠ second.1 := by
    intro eq
    have miss : step.node second.1 = none := step.allocate_fresh bag
    rw [← eq,old] at miss
    cases miss
  refine ⟨⟨d,first.1,first.2⟩,⟨d,second.1,second.2⟩,x,e,?_,?_,separate,
    Heap.allocate_preserves old bag,step.node_allocate bag,rfl,rfl,rfl,rfl⟩
  · exact ⟨o,node,own,rfl,h.allocate_fresh bag,h.node_allocate bag,
      fun _ _ prior => Heap.allocate_preserves prior bag⟩
  · exact ⟨t,Heap.node_setNode target t,later,rfl,step.allocate_fresh bag,step.node_allocate bag,
      fun _ _ prior => Heap.allocate_preserves prior bag⟩

end JsProof.Test262.LockedDescriptor
