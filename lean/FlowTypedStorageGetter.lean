import FlowTypedArrayConcreteGetter
import Test262TypedGetterObserve

/-! Use the actual derived receiver with the abstract typed-array
prototype as holder. The selected intrinsic observes the current capacity. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStorage
open Flow.Linear (Code machine effect expansion effect_of_implements)
open Objects (Heap Calls Key)
open TypedArrayStates (Layout target)
open TypedArrayFamily (address projection)
open TypedArrayInstances (Getter)
open TypedArrayConcreteComposition (perform dispatch)
open Objects.TypedArrays (Capacity)
variable {l : Layout} {c : Capacity} {g : Getter} {v : Objects.Value}

def getter (l : Layout) (c : Capacity) (g : Getter) (fallback : Calls Unit) :=
  Flow.OrdinaryAccess.get (perform (l.store c) fallback)
    (address .prototype l.kind) (TypedArrayProperties.propertyKey g.key) target 2

def Returned (l : Layout) (c : Capacity) (g : Getter) (v : Objects.Value) :=
  let h := projection l.kind .prototype g.key
  ∀ call, Flow.VM.Trace expansion (Flow.VM.start (getter l c g call) h)
    (Flow.VM.start (.done (.normal v)) h)

theorem returned_iff : Returned l c g v ↔ TypedGetter.Returned l c g v := by
  apply forall_congr'
  intro call
  rw [getter,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff (dispatch (l.store c) call),
    Objects.get_iff]

end JsProof.Test262.TypedStorage
