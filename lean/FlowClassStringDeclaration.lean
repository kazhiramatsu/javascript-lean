import FlowClassStringOverrideDeclare

/-! A declared function and its prototype occupy exactly the next two slots. Both the host state and every existing object, including its prototype, survive the declaration. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringOverride.OverrideFlow
open Objects
open StringScripts (World)
open StringFactory (keys)

theorem allocation_iff {h fn p u} :
    Flow.Runs Flow.Linear.machine allocate h (fn,p) u ↔ Declared h fn p u :=
  ⟨allocated,fun exact => allocate_iff.mpr exact.2⟩

theorem preserves {h : World} {fn p u} (actual : Declared h fn p u) :
    u.extra = h.extra ∧ fn = h.nodes.length ∧ p = fn + 1 ∧
    ∀ {i o}, h.node i = some o → u.node i = some o := by
  obtain ⟨_,run⟩ := actual
  cases run
  let f := Strings.Factory.functionNode keys (h.nodes.length + 1)
  let a := h.allocate f
  let b := a.2.allocate (Strings.Factory.prototypeNode keys 0 a.1)
  refine ⟨rfl,rfl,?_,?_⟩
  · change (h.nodes ++ [f]).length = h.nodes.length + 1
    rw [List.length_append]
    rfl
  intro i o found
  have different : i ≠ a.1 := Nat.ne_of_lt (Heap.node_lt found)
  exact (Heap.node_setNode_other b.2 different (functionNode b.1)).trans
    (Heap.allocate_preserves (Heap.allocate_preserves found f) _)

theorem fixed_allocation {h a p t b q u} (first : Declared h a p t) (second : Declared h b q u) :
    a = b ∧ p = q ∧ t = u := by
  have same := first.2.symm.trans second.2
  cases same
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.StringOverride.OverrideFlow
