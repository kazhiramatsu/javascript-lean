import Test262ArrayRangeAbruptRange

/-!
Reverse on one element and fill on an empty frozen array have no
property actions. A getter-only own property blocks unshift on a plain
array-like object whose length is absent.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRangeAbrupt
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
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open Properties (Fields)
open ArrayThis.Read (eq3)
open ArrayEdge.Read (throwing)
open Proxies

def frozen (xs : Elements) (name : String) (fn : ObjectId) (method : ArrayRange.Method)
    (args : List V) : Option Memory := do
  let h := initial.setNode introArray (literal xs)
  let (.normal true,t) ← Integrity.run Integrity.ordinary h introArray (.set .frozen) | none
  guard (checkedField t introArray (key name) (.object fn))
  let (.normal (.object i),u) ← run ArrayBorrow.ops t ⟨method,.object introArray,args⟩ 0 | none
  guard (decide (i = introArray ∧ u.extra.bad = false))
  return u

def Frozen (xs : Elements) (name : String) (fn : ObjectId) (method : ArrayRange.Method)
    (args : List V) (u : Memory) :=
  let h := initial.setNode introArray (literal xs)
  ∃ t, Integrity.Runs Integrity.ordinary h introArray (.set .frozen) (.normal true,t) ∧
    Get IteratorCells.invoke t introArray (key name) (.object introArray) t.nodes.length
      (.normal (.object fn),t) ∧
    Steps ArrayBorrow.ops t ⟨method,.object introArray,args⟩ 0 (.normal (.object introArray),u) ∧
    u.extra.bad = false

theorem no_actions {o h r out} (proof : Steps o h r 0 out) :
    ∃ plan u, ArrayRange.prepare o h r = some (.normal plan,u) ∧
      plan.script = [] ∧ out = (.normal plan.answer,u) := by
  obtain ⟨plan,u,result,ready,size,steps,eq⟩ := proof
  have empty := List.eq_nil_of_length_eq_zero size
  rw [empty] at steps
  cases steps
  exact ⟨plan,u,ready,empty,eq.symm⟩

theorem stopped {xs name fn m args u} (ok : frozen xs name fn m args = some u) :
    Frozen xs name fn m args u := by
  obtain ⟨⟨status,_⟩,integrity,rest⟩ := unpack ok
  cases status with
  | normal yes =>
    cases yes with
    | false => cases rest
    | true =>
      obtain ⟨_,found,rest⟩ := unpack rest
      obtain ⟨⟨reply,_⟩,done,rest⟩ := unpack rest
      cases reply with
      | normal v =>
        cases v with
        | object =>
          obtain ⟨_,checks,eq⟩ := unpack rest
          obtain ⟨rfl,valid⟩ := of_decide_eq_true (guarded checks)
          cases eq
          exact ⟨_,Integrity.run_iff.mp integrity,checked_get (guarded found),ran done,valid⟩
        | _ => cases rest
      | _ => cases rest
  | _ => cases rest

def readonly := initial.setNode source
  (plain.put (indexKey 0) (.accessor (some trapId) none true true))

def adding (d : Datum) : ArrayUpdate.Request := ⟨.ends .unshift,.object source,[.primitive d]⟩

def prepend (d : Datum) : Option Memory := do
  guard (ArrayEdge.resolved readonly "unshift" unshiftId)
  let (.typeError,t) ← ArrayUpdate.invoke ArrayBorrow.ops.edit readonly (adding d) 2 | none
  guard (!t.extra.bad)
  return t

def Denied (d : Datum) (t : Memory) :=
  ArrayEdge.resolved readonly "unshift" unshiftId = true ∧
  t.extra.bad = false ∧ ∃ n, ArrayUpdate.Executes ArrayBorrow.ops.edit readonly (adding d)
    (.typeError,t) n

theorem prepend_failed {d t} (ok : prepend d = some t) : Denied d t := by
  obtain ⟨_,found,rest⟩ := unpack ok
  obtain ⟨⟨status,_⟩,ran,rest⟩ := unpack rest
  cases status with
  | typeError =>
    obtain ⟨_,valid,eq⟩ := unpack rest
    cases eq
    obtain ⟨_,executes,_⟩ := ArrayUpdate.invoke_iff.mp ran
    exact ⟨guarded found,by simpa only [Bool.not_eq_true'] using guarded valid,_,executes⟩
  | _ => cases rest
end JsProof.Test262.ArrayRangeAbrupt
