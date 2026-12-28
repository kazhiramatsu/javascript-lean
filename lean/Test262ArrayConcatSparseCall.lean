import Test262ArrayConcatSparseSpread

/-!
Both calls use a species-allocated target. Obtain their complete
execution relation from a prototype gap and an explicit length write.
No indexed action is executed by the checker on a large gap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatSparse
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
open ArrayConcat.Sparse (free)


def call (h : Memory) (id n : Nat) : Option (Nat × Memory) := do
  guard (checkedField h id methodKey (.object methodId))
  guard (checkedField h global (key "obj") (.object control))
  let (.normal (i,dest),t) ← ArrayConcat.beginCall (ops id) h (.object id) | none
  guard (decide (i = id))
  guard (ready t id n)
  let (.normal (.object out),z) ← ArrayConcat.finish (ops id) dest t n | none
  guard (decide (out = dest))
  return (dest,z)

def Called (h : Memory) (id n dest : Nat) (z : Memory) :=
  Reads h id methodKey (.object methodId) ∧ Reads h global (key "obj") (.object control) ∧
    ArrayConcat.Executes (ops id) h (.object id) [.object control]
      (.normal (.object dest),z) n

theorem called {h id n dest z} (ok : call h id n = some (dest,z)) : Called h id n dest z := by
  obtain ⟨_,link,ok⟩ := unpack ok
  obtain ⟨_,binding,ok⟩ := unpack ok
  obtain ⟨⟨status,t⟩,start,ok⟩ := unpack ok
  cases status with
  | normal pair =>
    obtain ⟨i,k⟩ := pair
    obtain ⟨_,check,ok⟩ := unpack ok
    obtain ⟨_,early,ok⟩ := unpack ok
    obtain ⟨⟨reply,u⟩,finish,ok⟩ := unpack ok
    cases reply with
    | normal val =>
      cases val with
      | object j =>
        obtain ⟨_,sameId,done⟩ := unpack ok
        cases done
        have first : i = id := of_decide_eq_true (guarded check)
        have last : j = dest := of_decide_eq_true (guarded sameId)
        subst i j
        obtain ⟨receiver,arg,gap⟩ := segments (guarded early)
        exact ⟨checked_get (guarded link),checked_get (guarded binding),
          ArrayConcat.Sparse.spread (ordinary _) start receiver arg gap finish⟩
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

def silent (h : Memory) (obj n : Nat) :=
  checkedField h obj lengthKey (num n) && free h obj n

theorem compared {h i j n} (a : silent h i n = true) (b : silent h j n = true) :
    ArrayConcatItems.Same h i j n := by
  obtain ⟨left,xs⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨right,ys⟩ := Bool.and_eq_true_iff.mp b
  exact ⟨checked_get left,checked_get right,fun _ lt => ⟨.undef,
    ArrayConcat.Sparse.undefined _ xs lt,ArrayConcat.Sparse.undefined _ ys lt⟩⟩
end JsProof.Test262.ArrayConcatSparse
