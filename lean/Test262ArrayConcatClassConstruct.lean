import Test262ArrayConcatClassRealm

/-!
The class body evaluates an expression statement and completes normally.
It discards the value produced by the intrinsic call. The base constructor
then returns the original receiver and the Script binds that object.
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

def Program.values (p : Program) := p.actuals.map Value.primitive

def Program.construct (p : Program) : Option Memory := do
  guard (checkedField initial ctor protoKey (.object prototype))
  guard (decide (p.values.length ≤ Arrays.maxLength))
  let h := frame p.values
  guard (checkedField h arrayCtor applyKey (.object applyId))
  guard (checkedField h arrayCtor protoKey (.object arrayProto))
  let (_,t) ← callArray h arrayProto p.values
  let z ← bind t objKey selfId
  guard (decide (z.node selfId = some instanceObject))
  return z

def Program.Constructed (p : Program) (z : Memory) :=
  let h := frame p.values
  Reads initial ctor protoKey (.object prototype) ∧
  Reads h arrayCtor applyKey (.object applyId) ∧ Reads h arrayCtor protoKey (.object arrayProto) ∧
  (∃ discarded t,
    Called IteratorCells.invoke h selfId argumentsId arrayProto p.values discarded t ∧
    t.node selfId = some instanceObject ∧ selfId ≠ discarded ∧ bind t objKey selfId = some z) ∧
  Reads z global objKey (.object selfId) ∧ z.node selfId = some instanceObject

theorem constructed {p : Program} {z} (ok : p.construct = some z) : p.Constructed z := by
  obtain ⟨_,classProto,ok⟩ := unpack ok
  obtain ⟨_,count,ok⟩ := unpack ok
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨_,array,ok⟩ := unpack ok
  obtain ⟨⟨k,t⟩,done,ok⟩ := unpack ok
  obtain ⟨u,binding,ok⟩ := unpack ok
  obtain ⟨_,note,ok⟩ := unpack ok
  cases ok
  obtain ⟨this,args⟩ := active p.values
  have applied := Arguments.Apply.called this args (of_decide_eq_true (guarded count))
    IteratorCells.invoke done
  obtain ⟨same,diff⟩ := Arguments.Apply.dropped applied this
  exact ⟨checked_get (guarded classProto),checked_get (guarded method),
    checked_get (guarded array),⟨k,t,applied,same,diff,binding⟩,
    bound binding,of_decide_eq_true (guarded note)⟩
end JsProof.Test262.ArrayConcatClass
