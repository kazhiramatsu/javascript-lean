import ObjectArrayCreate
import ObjectArrayWrite

/-! ECMA-262 (2025) §§10.1.9.2 and 10.4.2.1, absent property on
the receiver and its whole prototype chain, writable length and
extensible receiver. The write changes the length and no other slot. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Arrays
open Assign
variable {S : Type} {h t : Heap S} {i j : ObjectId} {n m : Nat} {v w : Value}

def Slot (h : Heap S) (i : ObjectId) (n : Nat) (v : Value) :=
  ∃ o, h.node i = some o ∧ o.own (indexKey n) = some (.fresh v)

theorem Slot.read (slot : Slot h i n v) (call : Calls S) :
    Get call h i (indexKey n) (.object i) 3 (.normal v,h) := by
  obtain ⟨o,node,own⟩ := slot
  exact ⟨_,.own node own,.data⟩

theorem Slot.unique (a : Slot h i n v) (b : Slot h i n w) : v = w := by
  obtain ⟨o,node,slot⟩ := a
  obtain ⟨p,hit,val⟩ := b
  cases Option.some.inj (node.symm.trans hit)
  cases Option.some.inj (slot.symm.trans val)
  rfl

theorem slot_iff (e : h.node i = t.node i) : Slot h i n v ↔ Slot t i n v := by
  exact ⟨fun ⟨o,node,d⟩ => ⟨o,e.symm.trans node,d⟩,fun ⟨o,node,d⟩ => ⟨o,e.trans node,d⟩⟩

def insertAtEnd (h : Heap S) (i : ObjectId) (n : Nat) (v : Value) : Option (Heap S) := do
  let o ← h.node i
  if n < maxLength ∧ lengthOf o = some (n,true) ∧ search h i (indexKey n) 3 = some none ∧
      o.replacement (indexKey n) v = some (.fresh v) then
    let (true,next) := writeElement o n true (indexKey n) v | none
    return h.setNode i next
  else none

structure Inserted (h : Heap S) (i : ObjectId) (n : Nat) (v : Value) (t : Heap S) : Prop where
  miss : Search h i (indexKey n) 3 none
  changed : ∃ o next, h.node i = some o ∧ lengthOf o = some (n,true) ∧
    writeElement o n true (indexKey n) v = (true,next) ∧ t = h.setNode i next ∧
    t.node i = some next ∧ lengthOf next = some (n+1,true)
  slot : Slot t i n v
  earlier : ∀ m w, m < n → (Slot t i m w ↔ Slot h i m w)
  frame : ∀ j, j ≠ i → t.node j = h.node j

theorem inserted (ok : insertAtEnd h i n v = some t) : Inserted h i n v t := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next valid =>
    obtain ⟨bound,len,miss,fresh⟩ := valid
    split at rest
    next u wrote =>
      cases rest
      have idx := indexKey_parses bound
      have hit := Heap.node_setNode node u
      have size := write_length (index_ne_length idx) len wrote
      rw [eligible_iff.mpr ⟨_,idx,Nat.le_refl _⟩,idx] at size
      refine ⟨search_iff.mpr miss,⟨o,u,node,len,wrote,rfl,hit,size⟩,
        ⟨u,hit,(write_readback wrote).trans fresh⟩,?_,fun j ne => Heap.node_setNode_other _ ne _⟩
      intro m w small
      have lt := Nat.lt_trans small bound
      have ne : indexKey m ≠ indexKey n :=
        fun eq => Nat.ne_of_lt small (indexKey_injective lt bound eq)
      have frame := write_frame ne (indexKey_not_length lt) wrote
      constructor
      · rintro ⟨_,same,d⟩
        cases Option.some.inj (hit.symm.trans same)
        exact ⟨o,node,frame.symm.trans d⟩
      · rintro ⟨_,same,d⟩
        cases Option.some.inj (node.symm.trans same)
        exact ⟨u,hit,frame.trans d⟩
    next => cases rest
  next => cases rest

end JsProof.Objects.Arrays
