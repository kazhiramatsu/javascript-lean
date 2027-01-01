import FlowTypedRegionOrder
import FlowClassToPrimitiveExotic
import FlowLinearIsolate
import Test262TypedCtorBuffer

/-!
Argument hooks use the generic exotic and ordinary conversion machine.
The temporary heap holds the actual valueOf function or the thrown error.
After extraction, only the backing capacity and detachment count remain
visible to subsequent constructor arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorBufferComposition
open Objects TypedArrays Flow.Linear TypedCtorBuffer
open TypedArrayFamily (Features Factory Visits address)
open TypedArrayStates (bufferId targetId)
open TypedArrays.Region (Fault Constructed)
open TypedRegionComposition (Answer)
open DataViewFlow (Trace)
variable {host : Bool} {s t u : State} {e : Element} {b : Backing} {c : Call}
  {q : Claim} {out : Answer} {x : Check} {xs ys : List Check} {p : TypedCtorBuffer.Program}
  {strict : Bool}


def hook (n : Option Nat) : Code Coercion.World (Objects.Completion Objects.Value) :=
  Flow.Coercion.fromObject (Flow.Coercion.methods (Coercion.ops n)) 0 1 (some .number)

theorem hook_iff {n : Option Nat} {status : Objects.Completion Objects.Value} {h : Coercion.World} :
    Trace (hook n) (Coercion.realm s) status h ↔ Coercion.From s n (status,h) := by
  rw [Trace,Flow.VM.execution_iff]
  exact (Flow.Coercion.fromObject_iff (Flow.Coercion.models machine (Coercion.ops n))
    0 1 (some .number)).trans Conversion.Exotic.fromObject_iff

def toIndex : Objects.Completion Objects.Value → Except DataViews.Error Nat
  | .normal (.primitive (.number n)) => DataViews.toIndex n
  | .throwValue err => .error (.thrown err)
  | _ => .error .typeError

def converted (n : Option Nat) : TypedRegionComposition.Index State :=
  .read fun s =>
    (isolate (Coercion.realm s) (hook n)).bind fun result =>
      .write result.2.extra (.done (toIndex result.1))

theorem converted_eq {n : Option Nat} {status : Objects.Completion Objects.Value} {h : Coercion.World}
    (run : Coercion.From s n (status,h)) :
    effect (converted n) s = some (toIndex status,h.extra) := by
  have eq := trace_iff.mp (hook_iff.mpr run)
  rw [converted,effect,Flow.Linear.sequence,isolate_eq,eq]
  rfl

theorem called (s : State) (n : Nat) :
    effect (converted (some n)) s = some (TypedCtorBuffer.index n,s.drop) := by
  rw [converted_eq (Coercion.called s n),index_same]
  rfl

theorem thrown (s : State) :
    effect (converted none) s = some (.error (.thrown Coercion.exception),s) :=
  converted_eq (Coercion.thrown s).1

end JsProof.Test262.TypedCtorBufferComposition
