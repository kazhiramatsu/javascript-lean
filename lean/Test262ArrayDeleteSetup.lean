import Test262ArrayDeleteSpecial

/-!
Indexed writes to Array.prototype use array lengths and descriptors.
Deletions remove only configurable properties and preserve length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
def write (h : Memory) (id i : Nat) (v : V) : Option Memory := do
  guard (decide (i < Arrays.maxLength))
  let o ← h.node id
  let (n,true) ← Arrays.lengthOf o | none
  let (true,z) := Arrays.writeElement o n true (indexKey i) v | none
  return h.setNode id z

def Written (h : Memory) (id i : Nat) (v : V) (t : Memory) :=
  i < Arrays.maxLength ∧ ∃ o n z, h.node id = some o ∧ Arrays.lengthOf o = some (n,true) ∧
    Arrays.writeElement o n true (indexKey i) v = (true,z) ∧ t = h.setNode id z

def erase (h : Memory) (id i : Nat) : Option Memory := do
  guard (decide (i < Arrays.maxLength))
  let (.normal true,t) ← Deletion.remove h id (indexKey i) | none
  return t

def remove : Memory → List Nat → Option Memory
  | h,[] => some h
  | h,i::rest => do remove (← erase h source i) rest

inductive Removed : Memory → List Nat → Memory → Prop where
  | nil : Removed h [] h
  | step : i < Arrays.maxLength → Deletion.Removed h source (indexKey i) (.normal true,t) →
      Removed t ks u → Removed h (i::ks) u

variable {h t : Memory} {i id : Nat} {v : V} {ks : List Nat}

theorem written (ok : write h id i v = some t) : Written h id i v t := by
  obtain ⟨_,lt,rest⟩ := unpack ok
  obtain ⟨o,hit,rest⟩ := unpack rest
  obtain ⟨⟨n,w⟩,len,rest⟩ := unpack rest
  cases w with
  | false => cases rest
  | true =>
    dsimp only at rest
    cases result : Arrays.writeElement o n true (indexKey i) v with
    | mk yes z =>
      cases yes <;> rw [result] at rest <;> cases rest
      exact ⟨of_decide_eq_true (guarded lt),o,n,z,hit,len,result,rfl⟩

theorem Written.visible (ok : Written h id i v t) :
    Get IteratorCells.invoke t id (indexKey i) (.object id) t.nodes.length
      (.normal v,t) := by
  obtain ⟨_,o,n,z,node,_,edit,rfl⟩ := ok
  obtain ⟨d,replaced,_⟩ := Arrays.write_changed edit
  obtain ⟨e,c,desc,_⟩ := Object.replacement_spec replaced
  have hit := Arrays.write_readback edit
  rw [replaced,desc] at hit
  have after := Heap.node_setNode node z
  have found := (Search.own (n:=0) after hit).mono
    (Nat.lt_of_le_of_lt (Nat.zero_le id) (Heap.node_lt after))
  exact ⟨_,found,.data⟩

theorem erased (ok : erase h id i = some t) :
    i < Arrays.maxLength ∧ Deletion.Removed h id (indexKey i) (.normal true,t) := by
  obtain ⟨_,lt,rest⟩ := unpack ok
  obtain ⟨⟨status,_⟩,del,ok⟩ := unpack rest
  refine ⟨of_decide_eq_true (guarded lt),?_⟩
  cases status with
  | normal yes =>
    cases yes <;> cases ok
    exact Deletion.remove_iff.mp del
  | _ => cases ok

theorem remove_iff : remove h ks = some t ↔ Removed h ks t := by
  constructor
  · intro ok
    induction ks generalizing h with
    | nil => cases ok; exact .nil
    | cons i ks ih =>
      obtain ⟨u,del,rest⟩ := unpack ok
      exact .step (erased del).1 (erased del).2 (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | step lt del _ ih =>
      rw [remove,erase,decide_eq_true lt,Deletion.remove_iff.mpr del]
      exact ih

theorem Removed.length {o : Object} (ok : Removed h ks t) (node : h.node source = some o) :
    ∃ z, t.node source = some z ∧ Arrays.lengthOf z = Arrays.lengthOf o := by
  induction ok generalizing o with
  | nil => exact ⟨_,node,rfl⟩
  | step lt del _ ih =>
    obtain ⟨_,found,_,_,len⟩ := ArrayCallback.VisitDelete.length_frame del lt node
    obtain ⟨_,there,eq⟩ := ih found
    exact ⟨_,there,eq.trans len⟩
end JsProof.Test262.ArrayDelete
