import Test262ArrayConcatAccessOrder

/-!
The result and the log have separate expected array literals. For the
object-valued argument, comparison uses the original object identity.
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

def items (xs : List V) := Arrays.build (some arrayProto) xs.length (xs.map some)

def Names.messages (expected : Names) :=
  [message expected.constructorLabel,message expected.symbolLabel]

def observe (check : Check) (i : Nat) (h : Memory) : Option Memory := do
  let (j,t) := h.allocate (items [check.site.answer])
  guard (ArrayConcatItems.same t i j 1)
  let actual ← current t
  let (expected,u) := t.allocate (items check.expected.messages)
  guard (ArrayConcatItems.same u actual expected 2)
  return u

def Observed (check : Check) (i : Nat) (h z : Memory) :=
  let (j,t) := h.allocate (items [check.site.answer])
  let (expected,u) := t.allocate (items check.expected.messages)
  ArrayConcatItems.Same t i j 1 ∧
    ∃ actual, Reads t global callsKey (.object actual) ∧
      ArrayConcatItems.Same u actual expected 2 ∧ z = u

theorem observed {check i h z} (ok : observe check i h = some z) : Observed check i h z := by
  obtain ⟨_,first,ok⟩ := unpack ok
  obtain ⟨id,current,ok⟩ := unpack ok
  obtain ⟨_,second,ok⟩ := unpack ok
  cases ok
  exact ⟨ArrayConcatItems.compared (guarded first),id,resolved current,
    ArrayConcatItems.compared (guarded second),rfl⟩
end JsProof.Test262.ArrayConcatAccess
