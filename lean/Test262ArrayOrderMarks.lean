import Test262ArrayOrderRealm
import ObjectEffects

/-!
An arbitrary numeric mark becomes visible to both forms of the
undefined test. Indexed writes affect the mark array only, even when
its length grows past unvisited positions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOrder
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
open Compound.ArithmeticNumber (sum)
def emptyValue (byType : Bool) (v : V) :=
  if byType then GeneratorMeta.strict (IntrinsicType.typeOf (fun _ => false) v) (str "undefined")
  else GeneratorMeta.strict v .undef

def missing (h : Memory) (byType : Bool) (k : Nat) : Option Bool :=
  (Indexed.read h control (indexKey k)).map (emptyValue byType)

def mark (h : Memory) (i marker : Nat) : Option Memory := do
  guard (decide (i < Arrays.maxLength))
  let o ← h.node control
  let (n,true) ← Arrays.lengthOf o | none
  let (true,z) := Arrays.writeElement o n true (indexKey i) (num marker) | none
  return h.setNode control z

def Marked (h : Memory) (i marker : Nat) (t : Memory) :=
  ∃ o n z, h.node control = some o ∧ Arrays.lengthOf o = some (n,true) ∧
    Arrays.writeElement o n true (indexKey i) (num marker) = (true,z) ∧
    t = h.setNode control z

variable {h t : Memory} {i marker : Nat} {byType b : Bool}

theorem inspected (ok : missing h byType i = some b) :
    ∃ v, Get IteratorCells.invoke h control (indexKey i) (.object control) h.nodes.length
      (.normal v,h) ∧ emptyValue byType v = b := by
  obtain ⟨v,found,eq⟩ := Assign.map_some ok
  exact ⟨v,Indexed.get_data found _,eq⟩

theorem marked (ok : mark h i marker = some t) : Marked h i marker t := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨o,hit,rest⟩ := unpack rest
  obtain ⟨⟨n,w⟩,len,rest⟩ := unpack rest
  cases w with
  | false => cases rest
  | true =>
    dsimp only at rest
    cases write : Arrays.writeElement o n true (indexKey i) (num marker) with
    | mk yes z =>
      cases yes <;> rw [write] at rest <;> cases rest
      exact ⟨o,n,z,hit,len,write,rfl⟩

theorem Marked.frame (ok : Marked h i marker t) :
    t.node source = h.node source ∧ t.node global = h.node global := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
  exact ⟨Heap.node_setNode_other h (by decide) _,Heap.node_setNode_other h (by decide) _⟩

theorem Marked.visible (ok : Marked h i marker t) (byType : Bool) :
    missing t byType i = some false := by
  obtain ⟨o,n,z,node,_,write,rfl⟩ := ok
  obtain ⟨d,replaced,_⟩ := Arrays.write_changed write
  obtain ⟨e,c,desc,_⟩ := Object.replacement_spec replaced
  have hit := Arrays.write_readback write
  rw [replaced,desc] at hit
  have after := Heap.node_setNode node z
  have found := (Search.own (n:=0) after hit).mono
    (Nat.lt_of_le_of_lt (Nat.zero_le control) (Heap.node_lt after))
  rw [missing,Indexed.read,search_iff.mp found]
  cases byType <;> rfl

theorem unseen (b : Bool) : emptyValue b .undef = true := by
  cases b <;> rfl
end JsProof.Test262.ArrayOrder
