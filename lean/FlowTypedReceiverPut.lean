import FlowTypedCallbackWriteElement
import FlowTypedArrayMember
import FlowClassOrdinarySet
import FlowClassLinearFallback
import FlowLinearComponent
import Test262TypedArrayWriteSet

/-! Integer-indexed set with an explicit Receiver. A distinct receiver
takes the ordinary descriptor route only for an existing element.
Lift that operation into the heap component, keeping storage intact. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReceiver
open Flow.Linear (Code effect fetch)
open Objects (Key Calls Heap)
open TypedArrayWrite (Layout Primitive)
open Values (Number)
variable {S : Type} {c : Layout} {hook : Primitive S} {call : Calls S}
  {s t : TypedArrayWrite.State S} {x recv : Objects.Value} {k : Key} {n : Number}
  {result : Objects.Completion Bool} {fuel base : Nat}
open TypedIntrinsic (dispatch dispatches)
open TypedWriteComposition (put put_eq)

def heap : Flow.Linear.Projection (Heap S) (TypedArrayWrite.State S) :=
  Flow.Linear.projection TypedArrayWrite.State.heap (fun s h => {s with heap := h})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def setAt (hook : Primitive S) (call : Calls S) (c : Layout) (k : Key) (n : Number)
    (x recv : Objects.Value) : Code (TypedArrayWrite.State S) (Objects.Completion Bool) :=
  if recv = .object c.id then put hook c n x
  else .read fun s =>
    match (c.snapshot s).descriptor n with
    | none => .done (.normal true)
    | some d => heap.lift id (Flow.OrdinaryAccess.write (dispatch call) k x recv (some d))

theorem setAt_effect (hook : Primitive S) (call : Calls S) (c : Layout) (k : Key)
    (n : Number) (x recv : Objects.Value) (s : TypedArrayWrite.State S) :
    effect (setAt hook call c k n x recv) s = TypedArrayWrite.setAt hook call c s k n x recv := by
  rw [setAt,TypedArrayWrite.setAt]
  by_cases same : recv = .object c.id
  · rw [ite_eq_left same,ite_eq_left same,put_eq]
  · rw [ite_eq_right same,ite_eq_right same,effect]
    cases (c.snapshot s).descriptor n with
    | none => rfl
    | some d =>
      rw [Flow.Linear.lift_eq,Flow.Linear.effect_of_implements
        (Flow.OrdinaryAccess.write_iff (dispatches call) k x recv (some d))]
      rfl

theorem setAt_iff :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (setAt hook call c k n x recv) s)
      (Flow.VM.start (.done result) t) ↔
      TypedArrayWrite.SetAt hook call c s k n x recv (result,t) := by
  rw [Flow.Linear.trace_iff,setAt_effect,TypedArrayWrite.setAt_iff]

theorem storage (other : recv ≠ .object c.id)
    (run : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (setAt hook call c k n x recv) s)
      (Flow.VM.start (.done result) t)) : t.capacity = s.capacity ∧ t.bytes = s.bytes := by
  cases setAt_iff.mp run with
  | same eq _ => exact (other eq).elim
  | invalid => exact ⟨rfl,rfl⟩
  | other => exact ⟨rfl,rfl⟩

end JsProof.Test262.TypedReceiver
