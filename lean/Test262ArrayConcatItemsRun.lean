import Test262ArrayConcatItemsResult

/-!
Run the two comparisons against the same escaped arguments object.
The unobservable [] receiver uses the local literal slot anew at each
call. The expectations and concat results keep distinct allocation IDs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatItems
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
open Arguments.Selection (duplicate linked)


def Program.observe (p : Program) (h : Memory) : Tail → Option Memory
  | .thrown => raising h
  | .compare first none => first.run h
  | .compare first (some (n,second)) => do
    let u ← first.run h
    let v ← Definition.apply u (.length n)
    guard (p.coherent v)
    second.run (v.setNode source (literal []))

def Program.Observed (p : Program) (h z : Memory) : Tail → Prop
  | .thrown => Raised h z
  | .compare first none => first.Holds h z
  | .compare first (some (n,second)) =>
    ∃ u v, first.Holds h u ∧ Definition.Applied u (.length n) v ∧ p.Coherent v ∧
      second.Holds (v.setNode source (literal [])) z

theorem observed {p : Program} {h z tail} (ok : p.observe h tail = some z) :
    p.Observed h z tail := by
  cases tail with
  | thrown => exact raised ok
  | compare first more =>
    cases more with
    | none => exact result ok
    | some pair =>
      obtain ⟨n,second⟩ := pair
      obtain ⟨u,a,ok⟩ := unpack ok
      obtain ⟨v,b,ok⟩ := unpack ok
      obtain ⟨_,c,ok⟩ := unpack ok
      exact ⟨u,v,result a,applied b,synchronized (guarded c),result ok⟩

def Program.run (p : Program) : Option Memory := do
  let h ← p.start
  p.observe h p.tail

def Program.Completed (p : Program) (z : Memory) :=
  ∃ h, p.Start h ∧ p.Observed h z p.tail

theorem completed {p : Program} {z} (ok : p.run = some z) : p.Completed z := by
  obtain ⟨h,before,ok⟩ := unpack ok
  exact ⟨h,started before,observed ok⟩
end JsProof.Test262.ArrayConcatItems
