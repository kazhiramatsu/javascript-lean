import Test262ArrayConcatAccessSpread

/-!
One element is defined after both segments. The exact intermediate heaps
prove the observable getters are part of the same concat execution.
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

def concat (logId : Nat) (l : Names) (s : Site) (h : Memory) : Option (Nat × Memory) := do
  guard (checkedField h global callsKey (.object logId))
  let (j,t) ← prepare l s h
  guard (checkedField t global callsKey (.object logId))
  let u ← inspect l s t
  let (.normal (),v) ← l.ops.range.edit.create u j 0 s.arg | none
  let (.normal (.object k),z) ← ArrayConcat.finish l.ops j v 1 | none
  guard (decide (j=k))
  guard (!z.extra.bad)
  return (j,z)

def Ordered (logId : Nat) (l : Names) (s : Site) (h : Memory) (j : Nat) (z : Memory) :=
  ArrayConcat.Executes l.ops h (.object s.arrayId) [s.arg] (.normal (.object j),z) 1 ∧
    z.extra.bad = false ∧
    ∃ t u v, Reads h global callsKey (.object logId) ∧ Reads t global callsKey (.object logId) ∧
      Prepared l s h j t ∧ Inspected l s t u ∧
      l.ops.range.edit.create u j 0 s.arg = some (Completion.normal (),v) ∧
      ArrayConcat.finish l.ops j v 1 = some (Completion.normal (Objects.Value.object j),z)

theorem ordered {id l s h j z} (ok : concat id l s h = some (j,z)) : Ordered id l s h j z := by
  obtain ⟨_,old,ok⟩ := unpack ok
  obtain ⟨⟨_,t⟩,start,ok⟩ := unpack ok
  obtain ⟨_,next,ok⟩ := unpack ok
  obtain ⟨u,second,ok⟩ := unpack ok
  obtain ⟨⟨status,v⟩,write,ok⟩ := unpack ok
  cases status with
  | normal tokenUnit =>
    cases tokenUnit
    obtain ⟨⟨result,_⟩,done,ok⟩ := unpack ok
    cases result with
    | normal value =>
      cases value with
      | object =>
        obtain ⟨_,pair,ok⟩ := unpack ok
        obtain ⟨_,clean,ok⟩ := unpack ok
        cases ok
        obtain rfl := of_decide_eq_true (guarded pair)
        have earlier := prepared start
        have later := inspected second
        exact ⟨ArrayConcat.Order.one earlier.2.2 later.2.1 later.2.2 write done,
          by simpa only [Bool.not_eq_true'] using guarded clean,t,u,v,checked_get (guarded old),
          checked_get (guarded next),earlier,later,write,done⟩
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok


def WroteTo (id : Nat) (label : Text) (h t : Memory) :=
  Reads h global callsKey (.object id) ∧ Reads h id (key "push") (.object pushId) ∧
  ∃ n v, ArrayUpdate.Executes IteratorMutate.edit h (push id [message label]) (.normal v,t) n

theorem wrote_to {id label h t} (current : Reads h global callsKey (.object id))
    (done : Emitted label h t) : WroteTo id label h t := by
  obtain ⟨i,n,v,seen,method,call,_⟩ := done
  have same := (get_iff.mp current).symm.trans (get_iff.mp seen)
  cases same
  exact ⟨current,method,n,v,call⟩

theorem two_pushes {id l s h j z} (run : Ordered id l s h j z) :
    ∃ u t v, WroteTo id l.constructorLabel h u ∧
      ArraySpecies.via l.species u 0 (.object arrayCtor) = some (Completion.normal j,t) ∧
      WroteTo id l.symbolLabel t v := by
  obtain ⟨_,_,t,v,_,before,after,head,tail,_⟩ := run
  obtain ⟨u,ctor,alloc⟩ := head.2.1
  exact ⟨u,t,v,wrote_to before ctor.1,alloc,wrote_to after tail.1.1⟩
end JsProof.Test262.ArrayConcatAccess
