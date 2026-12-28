import Test262ArrayConcatClassInvoke

/-!
Check constructor lookup, prototype-chain membership, the original
receiver's identity in slot zero, and the full independent comparison.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatClass
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open ArrayConcatCreate (protoKey resolved Resolved resolved_ok)
open Arguments.Apply (callArray Called)

def Program.answer (p : Program) : List V := .object selfId :: p.expected.map Value.primitive
def Program.literal (p : Program) := Arrays.literal (some arrayProto) (p.answer.map some)

def Program.inspect (p : Program) (h : Memory) (k : Nat) : Option Memory := do
  guard (checkedField h global resultKey (.object k))
  guard (checkedField h k ctorKey (.object arrayCtor))
  guard (checkedField h ctor protoKey (.object prototype))
  let isInstance ← Lineage.contains h k prototype
  guard (decide (isInstance = p.wantsInstance))
  guard (checkedField h global objKey (.object selfId))
  let expected ← p.literal
  let (j,z) := h.allocate expected
  guard (checkedField z k (indexKey 0) (.object selfId))
  guard (ArrayConcatItems.same z k j p.answer.length)
  return z

def Program.Inspected (p : Program) (h : Memory) (k : Nat) (z : Memory) :=
  Reads h global resultKey (.object k) ∧ Reads h k ctorKey (.object arrayCtor) ∧
  Reads h ctor protoKey (.object prototype) ∧
  (p.wantsInstance = true ↔ Reach h k prototype) ∧ Reads h global objKey (.object selfId) ∧
  Reads z k (indexKey 0) (.object selfId) ∧
  ∃ o j, p.literal = some o ∧ h.allocate o = (j,z) ∧ ArrayConcatItems.Same z k j p.answer.length

theorem inspected {p : Program} {h k z} (ok : p.inspect h k = some z) : p.Inspected h k z := by
  obtain ⟨_,out,ok⟩ := unpack ok
  obtain ⟨_,constructor,ok⟩ := unpack ok
  obtain ⟨_,classProto,ok⟩ := unpack ok
  obtain ⟨b,test,ok⟩ := unpack ok
  obtain ⟨_,agrees,ok⟩ := unpack ok
  obtain ⟨_,self,ok⟩ := unpack ok
  obtain ⟨o,fresh,ok⟩ := unpack ok
  obtain ⟨_,head,ok⟩ := unpack ok
  obtain ⟨_,values,ok⟩ := unpack ok
  cases ok
  have eq := of_decide_eq_true (guarded agrees)
  rw [eq] at test
  exact ⟨checked_get (guarded out),checked_get (guarded constructor),checked_get (guarded classProto),
    Lineage.contains_iff test,checked_get (guarded self),checked_get (guarded head),
    o,_,fresh,rfl,ArrayConcatItems.compared (guarded values)⟩
end JsProof.Test262.ArrayConcatClass
