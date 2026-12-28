import Test262ArrayConcatSparseCall

/-!
Compare a dense expected literal by actual element reads. Compare a
new Array(n) expectation by a second prototype gap. In both cases the
observable result includes one equality per index and both length reads.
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


structure Pair where
  answer : Nat
  receiver : Nat
  heap : Memory

def prepare (h : Memory) (o : Object) : Pair :=
  let (answer,t) := h.allocate o
  let (receiver,u) := t.allocate (literal [])
  ⟨answer,receiver,u⟩

def Pair.Compared (p : Pair) (n : Nat) (z : Memory) :=
  ∃ i, Called p.heap p.receiver n i z ∧ ArrayConcatItems.Same z p.answer i n

def Program.first (p : Program) (h : Memory) : Option Memory := do
  let xs := p.values.map some
  guard (decide (xs.length ≤ Arrays.maxLength ∧ xs.length = p.initialSize))
  let pair := prepare h (literal xs)
  let (i,t) ← call pair.heap pair.receiver p.initialSize
  guard (ArrayConcatItems.same t pair.answer i p.initialSize)
  return t

def Program.First (p : Program) (h t : Memory) :=
  let xs := p.values.map some
  Arrays.literal (some arrayProto) (xs.map fun d => d.map Objects.Value.primitive) =
      some (literal xs) ∧
    xs.length = p.initialSize ∧ (prepare h (literal xs)).Compared p.initialSize t

def Program.last (p : Program) (h : Memory) : Option Memory := do
  guard (decide (p.expectedSize ≤ Arrays.maxLength ∧ p.expectedSize = p.updated))
  let pair := prepare h (Arrays.build (some arrayProto) p.expectedSize [])
  let (i,t) ← call pair.heap pair.receiver p.updated
  guard (silent t pair.answer p.updated)
  guard (silent t i p.updated)
  return t

def Program.Last (p : Program) (h t : Memory) :=
  let o := Arrays.build (some arrayProto) p.expectedSize []
  Arrays.Constructs (some arrayProto) [num p.expectedSize] (some o) ∧
    p.expectedSize = p.updated ∧ (prepare h o).Compared p.updated t

theorem first {p : Program} {h t} (ok : p.first h = some t) : p.First h t := by
  obtain ⟨_,size,ok⟩ := unpack ok
  obtain ⟨⟨i,u⟩,ran,ok⟩ := unpack ok
  obtain ⟨_,tests,ok⟩ := unpack ok
  cases ok
  obtain ⟨small,length⟩ := of_decide_eq_true (guarded size)
  exact ⟨IteratorCells.literal_ok small,length,i,called ran,
    ArrayConcatItems.compared (guarded tests)⟩

theorem last {p : Program} {h t} (ok : p.last h = some t) : p.Last h t := by
  obtain ⟨_,size,ok⟩ := unpack ok
  obtain ⟨⟨i,u⟩,ran,ok⟩ := unpack ok
  obtain ⟨_,left,ok⟩ := unpack ok
  obtain ⟨_,right,ok⟩ := unpack ok
  cases ok
  obtain ⟨small,length⟩ := of_decide_eq_true (guarded size)
  exact ⟨.length (Arrays.asLength_natural small),length,i,called ran,
    compared (guarded left) (guarded right)⟩
end JsProof.Test262.ArrayConcatSparse
