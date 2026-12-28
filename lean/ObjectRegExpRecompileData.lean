import ObjectRegExpRecompileOrder

/-! ECMA-262 (2025) B.2.4.1. With two branded operands the internal
operation does not read source, flags or individual flag properties.
Even hostile getters are irrelevant. Only the lastIndex data property
is updated, retaining all its attributes and all other properties. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpRecompile
open RegExpExec (lastKey)
variable {α S : Type} {m : Memory α S} {o : Object}

def reset (o : Object) :=
  o.put lastKey (.data positiveZero true false false)

theorem retained (o : Object) (ne : k ≠ lastKey) :
    (reset o).own k = o.own k :=
  o.own_put_other ne _

theorem reset_write {h : Heap S} (call : Calls S) (node : h.node i = some o)
    (cursor : o.own lastKey = some (.data v true false false)) :
    Set call h i lastKey positiveZero (.object i) 1
      (.normal true,h.setNode i (reset o)) := by
  apply set_iff.mpr
  rw [set,search,node]
  dsimp only
  rw [cursor]
  change writeData h lastKey positiveZero (.object i) = _
  rw [writeData,node]
  dsimp only
  rw [Object.replacement,cursor]
  rfl

theorem denied_write {h : Heap S} (call : Calls S) (node : h.node i = some o)
    (cursor : o.own lastKey = some (.data v false false false)) :
    Set call h i lastKey positiveZero (.object i) 1 (.normal false,h) := by
  apply set_iff.mpr
  rw [set,search,node]
  dsimp only
  rw [cursor]
  rfl

def changed (m : Memory α S) (i : ObjectId) (o : Object) (p : Slots α) (code : α) :=
  m.install i ⟨p.source,p.flags,code⟩ (m.heap.setNode i (reset o))

theorem copied (r : Runtime α S) (left : m.slots i = some q)
    (right : m.slots j = some p) (node : m.heap.node i = some o)
    (cursor : o.own lastKey = some (.data v true false false))
    (good : r.classify p.source p.flags = some (.valid code)) :
    compile r m (.object i) (.object j) .undef = some (.returned i,changed m i o p code) := by
  have brand : require m (.object i) = some i := by rw [require,left];rfl
  exact compiled_iff.mpr (.branded brand (.clone (p := p) right rfl
    (.valid good ⟨_,_,reset_write r.call node cursor,rfl⟩)))

theorem untouched (m : Memory α S) (p : Slots α) (code : α) (ne : j ≠ i) :
    (changed m i o p code).slots j = m.slots j ∧
    (changed m i o p code).heap.node j = m.heap.node j :=
  ⟨other _ _ _ ne,Heap.node_setNode_other _ ne _⟩

theorem readonly_copy (r : Runtime α S) (left : m.slots i = some q)
    (right : m.slots j = some p) (node : m.heap.node i = some o)
    (cursor : o.own lastKey = some (.data v false false false))
    (good : r.classify p.source p.flags = some (.valid code)) :
    compile r m (.object i) (.object j) .undef =
      some (.typeError,m.install i ⟨p.source,p.flags,code⟩ m.heap) := by
  have brand : require m (.object i) = some i := by rw [require,left];rfl
  exact copy_readonly (old := p) brand right good (denied_write r.call node cursor)

end JsProof.Objects.RegExpRecompile
