import Test262ArrayBorrowSort

/-!
Carry mutations of Boolean.prototype into every later ToObject.
No array result is presumed. The underlying copying relation checks
the requested method and RangeError path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBorrow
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

def Address.key : Address → Key
  | .length => lengthKey
  | .index i => indexKey i

def action (h : Memory) : Action → Option Memory
  | .write k d => setValue h boolProto k.key (.primitive d)
  | .delete k => do
    let (.normal true,t) ← Deletion.remove h boolProto k.key | none
    return t
  | .copy b c (some want) => do
    guard (ArrayCopy.resolved c.method h)
    let (i,t) ← ArrayCopy.normal ops h c (flag b)
    guard (ArrayCopy.compare t i want)
    return t
  | .copy b c none => do
    guard (ArrayCopy.resolved c.method h)
    let (.throwValue e,t) ← ArrayCopy.invoke ops h c.method (flag b) c.values | none
    guard (!t.extra.bad && freshError t e rangeProto)
    return t

def Effect (h : Memory) (a : Action) (t : Memory) : Prop :=
  match a with
  | .write k d =>
    Set IteratorCells.invoke h boolProto k.key (.primitive d) (.object boolProto)
      h.nodes.length (.normal true,t)
  | .delete k => Deletion.Removed h boolProto k.key (.normal true,t)
  | .copy b c (some want) =>
    ArrayCopy.resolved c.method h = true ∧ ∃ i,
      ArrayCopy.Produced ops h c (flag b) i t ∧ ArrayCopy.compare t i want = true
  | .copy b c none =>
    ArrayCopy.resolved c.method h = true ∧ ∃ e,
      ArrayCopy.Invoked ops h c.method (flag b) c.values (.throwValue e,t) ∧
      t.extra.bad = false ∧ freshError t e rangeProto = true

theorem effected {h c t} (ok : action h c = some t) : Effect h c t := by
  cases c with
  | write => exact assigned ok
  | delete =>
    obtain ⟨⟨status,_⟩,removed,rest⟩ := unpack ok
    cases status with
    | normal b =>
      cases b with
      | true => cases rest;exact Deletion.remove_iff.mp removed
      | false => cases rest
    | _ => cases rest
  | copy _ _ want =>
    cases want with
    | some =>
      obtain ⟨_,available,next⟩ := unpack ok
      obtain ⟨⟨_,_⟩,ran,rest⟩ := unpack next
      obtain ⟨_,compared,eq⟩ := unpack rest
      cases eq
      exact ⟨guarded available,_,ArrayCopy.normal_iff.mp ran,guarded compared⟩
    | none =>
      obtain ⟨_,available,next⟩ := unpack ok
      obtain ⟨⟨status,_⟩,ran,rest⟩ := unpack next
      cases status with
      | throwValue =>
        obtain ⟨_,checks,eq⟩ := unpack rest
        cases eq
        obtain ⟨valid,range⟩ := Bool.and_eq_true_iff.mp (guarded checks)
        exact ⟨guarded available,_,ArrayCopy.invoke_iff.mp ran,
          by simpa only [Bool.not_eq_true'] using valid,range⟩
      | _ => cases rest

def compared : Action → Bool
  | .copy _ _ (some _) => true
  | _ => false
end JsProof.Test262.ArrayBorrow
