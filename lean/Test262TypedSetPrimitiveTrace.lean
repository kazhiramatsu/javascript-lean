import Test262TypedSetPrimitiveRun

/-!
Recover the actual bytes and reason about contradictory expectations
for the very same fresh typed-array call. Outcomes are deterministic and
hold at every mutable factory visit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

open TypedSetGate (Origin Claim Call sample secondary layout isBig Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

open DataViews (History Admits replay Update)
open TypedSetStore (Readable)

variable {k : Family} {a : Task} {z : End State} {e : Element} {f : Factory}
  {half : Bool} {flags : Features} {xs : Column}

theorem All.find {fs : List Factory} (run : All k a z half fs) (hit : f ∈ fs)
    (seen : e ∈ k.elements half) : Realized k a z e f := by
  induction run with
  | done => cases hit
  | next types _ ih =>
    cases hit with
    | head => exact TypedArrayFamily.visits_iff.mp types _ seen
    | tail _ rest => exact ih rest

theorem OutcomeOf.readable (run : OutcomeOf k a (.cells xs) z)
    (hit : f ∈ factories .mutable flags) (seen : e ∈ k.elements half) (le : Bool) :
    ∃ log, TypedSetStore.Applied (record a.before.length e f) le a.before z.heap.extra.edits log ∧
      Readable (record a.before.length e f) le xs log := by
  have copy := (run.complete flags half).find hit seen
  obtain ⟨log,did⟩ := copy.bytes.replay le
  refine ⟨log,did,?_⟩
  rw [← run.returned.2.2.2.2]
  exact did.readable

theorem Executes.readback (run : Executes k a (.cells xs))
    (hit : f ∈ factories .mutable flags) (seen : e ∈ k.elements half) (le : Bool) :
    ∃ log : History, Admits Update.word log ∧
      ∀ pick, Admits pick log → ∀ i d, atIndex xs i = some d →
      ∀ (call : Calls State) (h : Memory) (fuel : Nat),
      TypedArrayIndex.fetch call ⟨record a.before.length e f,le,replay pick log⟩ h (indexKey i)
        target fuel = some (.normal (.primitive d),h) := by
  obtain ⟨_,done⟩ := run
  obtain ⟨log,_,read⟩ := done.readable hit seen le
  exact ⟨log,read.canonical,fun _ choice _ _ present => read.read choice present⟩

def Passed (p : Program) :=
  p.k ≠ .all ∧ p.tasks ≠ [] ∧ ∀ a ∈ p.tasks, Executes p.k a a.expected

def verify (p : Program) :=
  decide (p.k ≠ .all) && !p.tasks.isEmpty &&
    p.tasks.all (fun a => decide (a.actual p.k = some a.expected))

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨single,live⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨of_decide_eq_true single,fun empty => ?_,fun a hit => ?_⟩
  · rw [empty] at live;cases live
  exact executed (of_decide_eq_true single)
    (of_decide_eq_true ((Values.checked_all _ _).mp all a hit))
end JsProof.Test262.TypedSetPrimitive
