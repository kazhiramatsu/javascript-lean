import JModelIteratorConsumerAllocated

/-!
Project factory allocations and the source receiver relation. Only the class branch permits an unspecified intermediate heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorConsumerVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorApply (Env)
open IteratorInputs (userNext)
open IteratorPlan (hidden iterProto)
open IteratorConsumer (Mode Receiver plain mapper)
open Keyed.Constructor (nextKey valueKey)
variable {fn : ObjectId} {cls : Option ObjectId} {v : V} {recv : Receiver}
theorem allocate_iff {o : Objects.Object} :
    Ends (FromClient.allocate o) h i t ↔ h.allocate o = (i,t) := by
  rw [relation,Flow.Linear.runs_iff,FromClient.allocated,Option.some.injEq]

def Factory (h : Memory) (recv : Receiver) : Prop :=
  ∃ t u, Ends (FromClient.allocate IteratorShape.ordinaryFunction) h recv.fn t ∧
    Ends (FromClient.allocate (plain recv.fn)) t recv.id u ∧
    Prototypes.Modified u recv.id (some iterProto) (.normal true,recv.heap)

def Boundary (h : Memory) (v : V) (cls : Option ObjectId) (recv : Receiver) : Prop :=
  match cls with
  | some c => ClassBoundary h v c recv
  | none => Factory h recv

theorem projected :
    Boundary h v cls recv ↔ IteratorConsumer.Built h v cls recv := by
  cases cls with
  | some _ => exact boundary_iff
  | none =>
    exact exists_congr fun _ => exists_congr fun _ =>
      and_congr allocate_iff (and_congr allocate_iff Iff.rfl)

theorem within (run : Ends (build v cls) h (recv.id,recv.fn) recv.heap) :
    Boundary h v cls recv := projected.mpr (checked_build run)

end JsProof.JSCert.Registered.IteratorConsumerVM
