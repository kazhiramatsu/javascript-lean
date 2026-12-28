import Test262ArrayConcatClassRead

/-!
Class declarations are lexical. The two distinct var names have own
writable global bindings. Function.prototype.apply is inherited through
the Array constructor's internal prototype.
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

def ctor := 31
def prototype := 32
def applyId := 33
def applyKey := key "apply"
def ctorKey := key "constructor"
def objKey := key "obj"
def resultKey := key "result"

def initial : Memory :=
  let h := ArrayConcatItems.initial plain plain plain
  let f := plain.put (key "call") (.data (.object callId) true false true)
  let parent := f.put applyKey (.data (.object applyId) true false true)
  let a := {IteratorCells.arrayConstructor with prototype:=some functionProto}
  let h := (h.setNode arrayCtor a).setNode functionProto parent
  let c := ArrayAt.fn.put protoKey (.data (.object prototype) false false false)
  let p := plain.put ctorKey (.data (.object ctor) true false true)
  {h with nodes:=h.nodes ++ [c,p,ArrayAt.fn]}

def instanceObject : Object := {prototype:=some prototype}
def selfId := (initial.allocate instanceObject).1
def receiver := (initial.allocate instanceObject).2
def argumentsId := receiver.nodes.length
def frame (vs : List V) := (receiver.allocate (Arguments.visible root vs)).2

theorem available :
    Reads initial ctor protoKey (.object prototype) ∧ Reads initial prototype ctorKey (.object ctor) ∧
    initial.node selfId = none ∧ receiver.node selfId = some instanceObject :=
  ⟨checked_get rfl,checked_get rfl,initial.allocate_fresh _,initial.node_allocate _⟩

theorem active (vs : List V) :
    (frame vs).node selfId = some instanceObject ∧
    (frame vs).node argumentsId = some (Arguments.visible root vs) :=
  ⟨Heap.allocate_preserves available.2.2.2 _,receiver.node_allocate _⟩

def bind (h : Memory) (name : Key) (i : Nat) : Option Memory := do
  let o ← h.node global
  guard (o.own name).isNone
  let t := h.setNode global (o.put name (.data (.object i) true true false))
  guard (checkedField t global name (.object i))
  return t

theorem bound {h name i t} (ok : bind h name i = some t) :
    Reads t global name (.object i) := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,seen,ok⟩ := unpack ok
  cases ok
  exact checked_get (guarded seen)
end JsProof.Test262.ArrayConcatClass
