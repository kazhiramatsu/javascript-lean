import Test262ArrayConcatAccessObserve

/-!
Both runs share the getter objects. Each successful run proves the
observed result, its exact log identity, and the two ordered calls.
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

def phase (labels : Names) (log : Nat) (check : Check) (h : Memory) : Option Memory := do
  let t ← install check.site h
  let (j,u) ← concat log labels check.site t
  guard (checkedField u global callsKey (.object log))
  observe check j u

def Phase (labels : Names) (log : Nat) (check : Check) (h z : Memory) :=
  ∃ t j u, Installed check.site h t ∧ Ordered log labels check.site t j u ∧
    Reads u global callsKey (.object log) ∧ Observed check j u z

theorem phase_done {labels log check h z} (ok : phase labels log check h = some z) :
    Phase labels log check h z := by
  obtain ⟨t,install,ok⟩ := unpack ok
  obtain ⟨⟨j,u⟩,ran,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  exact ⟨t,j,u,installed install,ordered ran,checked_get (guarded same),observed ok⟩

def Program.first (p : Program) : Check := ⟨.receiver p.input p.output,p.before⟩
def Program.second (p : Program) : Check := ⟨.argument,p.after⟩

def Program.run (p : Program) : Option Memory := do
  let t ← phase p.labels firstLog p.first initial
  guard (decide (firstLog ≠ t.nodes.length))
  let u ← nextLog t
  phase p.labels t.nodes.length p.second u

def Program.Completed (p : Program) (z : Memory) :=
  ∃ t u, Phase p.labels firstLog p.first initial t ∧ firstLog ≠ t.nodes.length ∧
    NextLog t u ∧ Phase p.labels t.nodes.length p.second u z

theorem completed {p : Program} {z} (ok : p.run = some z) : p.Completed z := by
  obtain ⟨t,first,ok⟩ := unpack ok
  obtain ⟨_,distinct,ok⟩ := unpack ok
  obtain ⟨u,changed,ok⟩ := unpack ok
  exact ⟨t,u,phase_done first,of_decide_eq_true (guarded distinct),reset changed,phase_done ok⟩
end JsProof.Test262.ArrayConcatAccess
