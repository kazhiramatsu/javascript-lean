import JModelKeyIterationScan
import JModelEnumerationPhase
import FlowClassCopyMethods

/-!
The first own-keys operation must resolve a live node. On ordinary
objects the generic enumeration machine agrees exactly with the short
snapshot evaluator, including allocation, descriptor queries and order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.KeyVisit
open Test262 Test262.KeyIteration
open Objects (ObjectId Heap)
open Flow.Linear (Code machine insist insisting fetch fetching)
open AsyncMachine (Ends)
open Values (Text)
variable {h t u : KeyIteration.World} {xs ys : List KeyIteration.Setup} {i j : ObjectId}
  {temp : Option ObjectId} {api : KeyIteration.API} {out : Objects.Enumerate.Trace KeyIteration.Context}
  {p : KeyIteration.Program} {strict : Bool} {src : String}

def handler : Flow.PropertyTransfer.Handler KeyIteration.Context :=
  Flow.PropertyTransfer.assignment (ArrayLengthVM.fire invoke) (fun _ _ => none)

theorem handles : Flow.PropertyTransfer.Handles ops.base handler :=
  Flow.PropertyTransfer.assignment_iff (ArrayLengthVM.dispatched invoke) _

def Collected (h : KeyIteration.World) (i : ObjectId) (api : KeyIteration.API)
    (out : Objects.Enumerate.Trace KeyIteration.Context) :=
  Enumeration.Run ops handler h (Objects.Enumerate.program api.method (.object i)) out

theorem collected : Collected h i api out ↔
    Objects.Enumerate.Enumerates ops h api.method (.object i) out :=
  Enumeration.run_iff handles

theorem live (ran : Collected h i api out) : (h.node i).isSome = true := by
  have hit := Objects.Enumerate.run_iff.mpr (collected.mp ran)
  cases node : h.node i with
  | some => rfl
  | none =>
    have miss : (Objects.Assign.Request.keys i).invoke ops.base h = none := by
      change (h.node i).map _ = none
      rw [node]; rfl
    rw [Objects.Enumerate.object_start,Objects.Enumerate.collect,Objects.Enumerate.runPhase,
      Objects.Assign.ask,Objects.Assign.Plan.run,miss] at hit
    cases hit

theorem exact_snapshot : Collected h i api out ↔ KeyIteration.snapshot h i api = some out :=
  ⟨fun ran => snapshot_iff.mpr ⟨live ran,collected.mp ran⟩,
    fun ok => collected.mpr (snapshot_iff.mp ok).2⟩

theorem same_events {other} (left : Collected h i api out) (right : Collected h i api other) :
    out = other := Option.some.inj ((exact_snapshot.mp left).symm.trans (exact_snapshot.mp right))

theorem allocation (ok : Collected h i api out) (answer : out.result = .normal j) :
    Objects.Enumerate.ResultArray ops out j :=
  Enumeration.allocated handles ok answer

end JsProof.JSCert.Registered.KeyVisit
