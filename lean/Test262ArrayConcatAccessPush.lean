import Test262ArrayConcatAccessInstall

/-!
Each accessor performs a real Get of calls, then a Get of push on that
array, followed by the ordinary length, element and final length writes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatAccess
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
open ArrayConcatItems (arguments)


def current (h : Memory) : Option Nat := do
  let .object i ← Indexed.read h global callsKey | none
  return i

theorem resolved {h i} (ok : current h = some i) : Reads h global callsKey (.object i) := by
  obtain ⟨v,seen,ok⟩ := unpack ok
  cases v with
  | object => cases ok;exact Indexed.get_data seen _
  | _ => cases ok

def message (label : Text) : V := .primitive (.text label)

def emit (label : Text) (h : Memory) : Option Memory := do
  let i ← current h
  guard (checkedField h i (key "push") (.object pushId))
  let (.normal _,t) ← ArrayUpdate.invoke IteratorMutate.edit h (push i [message label]) 2 | none
  return t

def Emitted (label : Text) (h t : Memory) :=
  ∃ i n v, Reads h global callsKey (.object i) ∧ Reads h i (key "push") (.object pushId) ∧
    ArrayUpdate.Executes IteratorMutate.edit h (push i [message label]) (.normal v,t) n ∧ n ≤ 2

theorem emitted {label h t} (ok : emit label h = some t) : Emitted label h t := by
  obtain ⟨i,fresh,ok⟩ := unpack ok
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨⟨status,_⟩,call,ok⟩ := unpack ok
  cases status with
  | normal v =>
    cases ok
    obtain ⟨n,path,short⟩ := ArrayUpdate.invoke_iff.mp call
    exact ⟨i,n,v,resolved fresh,checked_get (guarded method),path,short⟩
  | _ => cases ok

def returnedValue (f : Nat) : V :=
  if f = ctorGetter then .object arrayCtor else .undef

def Names.label (labels : Names) (f : Nat) :=
  if f = ctorGetter then labels.constructorLabel else labels.symbolLabel

def Names.call (labels : Names) : Calls State := fun f receiver args h =>
  if (f = ctorGetter ∨ f = symbolGetter) ∧ args = [] then
    match emit (labels.label f) h with
    | none => ArrayCopy.unknown h
    | some t => (.normal (returnedValue f),t)
  else IteratorCells.invoke f receiver args h
end JsProof.Test262.ArrayConcatAccess
