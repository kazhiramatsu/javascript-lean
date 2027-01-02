import FlowTypedSetPrimitivePort
import FlowTypedSetStoreBuilds
import Test262TypedSetPrimitive

/-! Check the method result and wrapper identity in the same execution.
Every factory and element layout must realize those same edits. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPrimitiveComposition
open TypedSetPrimitive
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open Flow.Linear (Code effect sequence fetch require)
open GeneratorMeta (V)
open Values (Datum)
variable {h t : Memory} {e : Element} {f : Factory} {k : Family} {n : Nat}
  {v : V} {normalize : Datum → Option Datum}
open Objects.TypedArrays.Transfer (End)
open TypedSetStore (Representative)
open TypedSetStoreComposition (buildBoth both_iff assertResult assert_iff)
open TypedSetGateComposition (Linked)
open TypedArraySetup (factories)
open TypedTransferPlans (each ready)
open DataViewFlow (Trace)
variable {a : Task} {z : End State} {half : Bool} {fs : List Factory}
  {x y : TypedSetPrimitive.Result} {p : TypedSetPrimitive.Program}

def Roster (k : Family) (a : Task) (z : End State) (half : Bool) (fs : List Factory) :=
  let kinds := k.elements half
  DataViewFlow.Trace (TypedArrayVisits.table
    (fun f e => buildBoth a.before z.heap.extra.edits e f) kinds fs)
    () (TypedArrayVisits.expected kinds fs) () ∧
  ∀ f ∈ fs, ∀ e ∈ kinds,
    Representative (ops k a.before.length) a.before.length e f ∧
    ∀ cap, Linked (TypedStaticStore.layout a.before.length e f) cap

theorem roster_iff : Roster k a z half fs ↔ All k a z half fs := by
  have loop : All k a z half fs ↔
      ∀ f ∈ fs, Visits (Realized k a z · f) (k.elements half) := by
    apply each .done _ fs
    intro x xs
    exact ⟨fun h => by cases h with | next a b => exact ⟨a,b⟩,fun h => .next h.1 h.2⟩
  unfold Roster
  dsimp only
  rw [loop,TypedArrayVisits.all_steps]
  constructor
  · rintro ⟨run,side⟩ f m
    apply TypedArrayFamily.visits_iff.mpr
    intro e j
    exact ⟨(side f m e j).1,both_iff.mp ⟨run f m e j,(side f m e j).2⟩⟩
  · intro ok
    have fired := fun f m e j => TypedArrayFamily.visits_iff.mp (ok f m) e j
    exact ⟨fun f m e j => (both_iff.mpr (fired f m e j).bytes).1,
      fun f m e j => ⟨(fired f m e j).layout,(both_iff.mpr (fired f m e j).bytes).2⟩⟩

def inspect (a : Task) (x : TypedSetPrimitive.Result) (z : End State) : Code Unit Unit :=
  assertResult (fetch (a.observe z) .done) x

theorem inspect_iff : Trace (inspect a x z) () () () ↔ a.observe z = some x := by
  rw [inspect,assert_iff,DataViewFlow.Trace,Flow.VM.execution_iff,Flow.Linear.fetch_done,
    and_iff_left rfl]

def trial (k : Family) (a : Task) (x : TypedSetPrimitive.Result) (n : Nat) : Code Unit Unit :=
  (TypedTransferPlans.run (port some k) a.context (ops k a.before.length)
    initial .start n).bind (inspect a x)

def Witnessed (k : Family) (a : Task) (z : End State) :=
  Flow.TypedTransfer.Execution (port some k) a.context (ops k a.before.length)
    initial .start z

theorem witnessed_iff : Witnessed k a z ↔
    Objects.TypedArrays.Transfer.Runs a.context (ops k a.before.length) initial .start z :=
  Flow.TypedTransfer.execution_iff (models some k a.before.length)

def Physical (k : Family) (a : Task) := ∀ z, Witnessed k a z →
  ∀ (flags : Features) (half : Bool), Roster k a z half (factories .mutable flags)

theorem execution_iff : (ready (trial k a x) ∧ Physical k a) ↔ Executes k a x := by
  unfold ready trial ops
  rw [TypedTransferPlans.observe_iff (models some k a.before.length)]
  constructor
  · rintro ⟨⟨z,run,result⟩,side⟩
    exact ⟨z,run,inspect_iff.mp result,fun flags half =>
      roster_iff.mp (side z (witnessed_iff.mpr run) flags half)⟩
  · rintro ⟨z,ok⟩
    refine ⟨⟨z,ok.machine,inspect_iff.mpr ok.result⟩,fun u ran flags half => ?_⟩
    cases ok.machine.unique (witnessed_iff.mp ran)
    exact roster_iff.mpr (ok.complete flags half)

end JsProof.Test262.TypedSetPrimitiveComposition
