import FlowClassOrdinaryGet
import FlowClassLinearScope
import FlowLinearIsolate
import FlowLinearGuard

/-! Ordinary property access on a projected intrinsic heap. Every
access keeps the accessor receiver and the exact caller heap effects. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedIntrinsic
open Objects (ObjectId Key Heap Calls Get)
open Flow.Linear (machine expansion emit)
variable {S : Type} {call : Calls S} {h t : Heap S} {key : Key}
  {id fuel : Nat} {out : Objects.Completion Objects.Value}

def dispatch (call : Calls S) : Flow.OrdinaryAccess.Dispatcher S Empty Empty :=
  fun fn target args => emit (call fn target args)

theorem dispatches (call : Calls S) :
    Flow.OrdinaryAccess.Dispatches machine (dispatch call) call := by
  intro fn self args before result after
  rw [Flow.Linear.runs_iff]
  rfl

def read (call : Calls S) (id : ObjectId) (key : Key) (fuel : Nat) :=
  Flow.OrdinaryAccess.get (dispatch call) id key (.object id) fuel

theorem read_iff :
    Flow.Runs machine (read call id key fuel) h out t ↔
    Get call h id key (.object id) fuel (out,t) := by
  rw [read,Objects.get_iff,Flow.OrdinaryAccess.get_iff (dispatches call)]

def Read (call : Calls S) (h : Heap S) (id : ObjectId) (key : Key) (fuel : Nat)
    (out : Objects.Completion Objects.Value) (t : Heap S) :=
  Flow.VM.Trace expansion (Flow.VM.start (read call id key fuel) h) (Flow.VM.start (.done out) t)

theorem trace_iff :
    Read call h id key fuel out t ↔ Get call h id key (.object id) fuel (out,t) :=
  Flow.VM.execution_iff.trans read_iff

end JsProof.Test262.TypedIntrinsic
