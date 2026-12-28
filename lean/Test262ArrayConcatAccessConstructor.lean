import Test262ArrayConcatAccessLookup

/-!
The constructor getter emits before the intrinsic species allocation.
The state passed to the subsequent spreadability test includes both.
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

def prepare (l : Names) (s : Site) (h : Memory) : Option (Nat × Memory) := do
  guard (checkedField h s.arrayId methodKey (.object methodId))
  guard (hasGetter h s.arrayId ctorKey ctorGetter)
  let t ← emit l.constructorLabel h
  let (.normal j,u) ← ArraySpecies.via l.species t 0 (.object arrayCtor) | none
  return (j,u)

def Prepared (l : Names) (s : Site) (h : Memory) (j : Nat) (u : Memory) :=
  Reads h s.arrayId methodKey (.object methodId) ∧
  (∃ t, Called l h s.arrayId ctorKey ctorGetter t ∧
    ArraySpecies.via l.species t 0 (.object arrayCtor) = some (Completion.normal j,u)) ∧
  ArrayConcat.beginCall l.ops h (.object s.arrayId) = some (Completion.normal (s.arrayId,j),u)

theorem prepared {l s h j u} (ok : prepare l s h = some (j,u)) : Prepared l s h j u := by
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨_,desc,ok⟩ := unpack ok
  obtain ⟨t,effect,ok⟩ := unpack ok
  obtain ⟨⟨status,_⟩,selected,ok⟩ := unpack ok
  cases status with
  | normal =>
    cases ok
    have hit : Called l h s.arrayId ctorKey ctorGetter t :=
      called (Or.inl rfl) (guarded desc) effect
    exact ⟨checked_get (guarded method),⟨t,hit,selected⟩,
      ArrayConcat.Order.begin_after_ctor (ops:=l.ops) (species:=l.species)
        (h:=h) (u:=t) (ctor:=.object arrayCtor) (id:=s.arrayId)
        (fun _ _ => rfl) (array s h) (get_iff.mp hit.2) selected⟩
  | _ => cases ok
end JsProof.Test262.ArrayConcatAccess
