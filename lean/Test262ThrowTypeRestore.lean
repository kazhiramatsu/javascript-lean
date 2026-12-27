import Test262ThrowTypeHeap

/-!
The ordinary helper deletes a configurable own accessor without
touching its getter or setter. Restoration reintroduces the original
slot at the end, preserving other properties and all call observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ThrowType
open Values Objects

variable {h : Store} {o : Object} {k : Name} {g s : ObjectId}

def restricted (g s : ObjectId) : Descriptor :=
  .accessor (some g) (some s) false true

theorem not_enumerated {q : Key} (node : h.node proto = some o)
    (own : o.own q = some (restricted g s)) :
    ¬ Test262.Properties.Enumerates h proto q := by
  intro trace
  cases trace with
  | own present hit visible =>
    cases Option.some.inj (node.symm.trans present)
    rw [own] at hit
    cases hit; cases visible
  | parent present absent _ _ =>
    cases Option.some.inj (node.symm.trans present)
    rw [own] at absent
    cases absent

theorem checked_delete (node : h.node proto = some o)
    (own : o.own k.key = some (restricted g s)) (restore : Bool) :
    verify h k false true restore =
      let deleted := h.setNode proto (o.erase k.key)
      if restore then recover deleted k (restricted g s) else some deleted := by
  obtain ⟨del,present,gone⟩ := Test262.Properties.delete_present node own rfl
  have prior : snapshot h k = some (restricted g s) := by
    rw [snapshot,node]; exact own
  let deleted := h.setNode proto (o.erase k.key)
  rw [verify,prior,del]
  change (do
    let o ← deleted.node proto
    guard (o.own k.key).isNone
    if restore then recover deleted k (restricted g s) else return deleted) =
      if restore then recover deleted k (restricted g s) else some deleted
  change deleted.node proto = some (o.erase k.key) at present
  rw [present]
  change (do
    guard ((o.erase k.key).own k.key).isNone
    if restore then recover deleted k (restricted g s) else return deleted) = _
  rw [gone]
  cases restore <;> rfl

theorem restored (node : h.node proto = some o)
    (own : o.own k.key = some (restricted g s)) (openObject : o.extensible = true) :
    let after := (o.erase k.key).put k.key (restricted g s)
    ∃ t, verify h k false true true = some t ∧ t.node proto = some after ∧
      t.extra = h.extra ∧ after.own k.key = some (restricted g s) ∧
      Objects.Properties.Applied (o.erase k.key) k.key
        (.full (restricted g s)) after ∧
      (∀ other, other ≠ k.key → after.own other = o.own other) := by
  let deleted := h.setNode proto (o.erase k.key)
  let after := (o.erase k.key).put k.key (restricted g s)
  have live : deleted.node proto = some (o.erase k.key) := Heap.node_setNode node _
  have applied : Objects.Properties.Applied (o.erase k.key) k.key
      (.full (restricted g s)) after :=
    add_fresh _ openObject (o.own_erase _)
  refine ⟨deleted.setNode proto after,?_,Heap.node_setNode live _,rfl,
    Object.own_put ..,applied,?_⟩
  · rw [checked_delete node own]
    change recover deleted k _ = _
    rw [recover,live]
    refine repack rfl ?_
    exact repack (Objects.Properties.define_iff.mpr applied) rfl
  · intro q ne
    exact (Object.own_put_other _ ne _).trans (o.own_erase_other ne)

theorem preserved (node : h.node proto = some o)
    (own : o.own k.key = some (restricted g s)) (openObject : o.extensible = true)
    {t : Store} (ok : verify h k false true true = some t) :
    snapshot t k = snapshot h k ∧ t.extra = h.extra ∧
      ∀ q, q ≠ k.key → (t.node proto).bind (fun p => p.own q) = o.own q := by
  obtain ⟨_,verified,updated,untouched,original,_,other⟩ := restored node own openObject
  cases Option.some.inj (verified.symm.trans ok)
  refine ⟨?_,untouched,?_⟩
  · rw [snapshot,updated,snapshot,node]
    exact original.trans own.symm
  · intro q ne
    rw [updated]
    exact other q ne

theorem deleted (node : h.node proto = some o)
    (own : o.own k.key = some (restricted g s)) :
    ∃ t, verify h k false true false = some t ∧ snapshot t k = none ∧ t.extra = h.extra := by
  refine ⟨h.setNode proto (o.erase k.key),?_,?_,rfl⟩
  · rw [checked_delete node own]; rfl
  · rw [snapshot,Heap.node_setNode node _]
    exact o.own_erase _
end JsProof.Test262.ThrowType
