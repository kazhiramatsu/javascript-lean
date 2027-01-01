import FlowTypedArrayMember
import FlowTypedArrayBrandDispatch
import FlowClassLinearFallback
import Test262TypedArrayConcrete

/-! A named accessor is inherited from the shared typed prototype.
Dispatch receives the original concrete prototype. A missing model
uses the caller's fallback. A modeled abrupt result is retained. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayConcreteComposition
open Objects (Calls Heap ObjectId Descriptor)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Field address projection holderNode holder_node)
open TypedArrayBrands (Node Store)
open TypedArrayInstances (Getter initial created)
open TypedArrayChecks (Target)
open TypedArrayConcrete (Throwing proto)
open Flow (Runs)
variable {site : Target} {expected : BuiltinProbe.Expectation} {field : Field}
  {kind other : Element} {fb : Calls Unit}
open Flow.Linear (Code machine expansion effect require require_iff isolate)
open TypedArrayBrands (Observation V)
variable {getter : Getter} {out : Objects.Completion V} {th : Throwing}

def perform (store : Store) (fallback : Calls Unit) :
    Flow.OrdinaryAccess.Dispatcher Unit Empty Empty := fun fn this args =>
  Flow.Linear.onBlocked
    ((isolate store (TypedArrayBrandComposition.applied (.object fn) this args)).bind
      fun r => .done r.1.completion)
    (TypedIntrinsic.dispatch fallback fn this args)

theorem dispatch (store : Store) (fallback : Calls Unit) :
    Flow.OrdinaryAccess.Dispatches machine (perform store fallback)
      (TypedArrayInstances.dispatch store fallback) := by
  intro fn this args h value t
  rw [Flow.Linear.runs_iff,perform,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,
    Flow.Linear.sequence,Flow.Linear.isolate_eq,TypedArrayBrandComposition.applied_eq]
  dsimp only [TypedArrayInstances.dispatch]
  cases TypedArrayBrands.call store (.object fn) this args <;> rfl

def get (kind : Element) (g : Getter) (fallback : Calls Unit) :=
  let receiver := address .prototype kind
  Flow.OrdinaryAccess.get (perform initial fallback) receiver
    (TypedArrayProperties.propertyKey g.key) (.object receiver) 2

def Retrieved (kind : Element) (g : Getter) (out : Objects.Completion V) :=
  let h := projection kind .prototype g.key
  ∀ fallback, Flow.VM.Trace expansion (Flow.VM.start (get kind g fallback) h)
    (Flow.VM.start (.done out) h)

theorem retrieved_iff :
    Retrieved kind getter out ↔ TypedArrayInstances.Returns kind getter out := by
  unfold Retrieved TypedArrayInstances.Returns
  dsimp only
  apply forall_congr'
  intro fallback
  rw [Flow.VM.execution_iff,get,Objects.get_iff,Flow.OrdinaryAccess.get_iff (dispatch initial fallback)]

def Raised (p : Throwing) :=
  p.expected = .typeError ∧ p.getter.result = .fail .slot ∧ Retrieved p.kind p.getter .typeError

theorem raised_iff : Raised th ↔ Throwing.Raised th :=
  ⟨fun ⟨e,c,t⟩ => ⟨e,c,retrieved_iff.mp t⟩,
    fun r => ⟨r.expected,r.cause,retrieved_iff.mpr r.retrieval⟩⟩

end JsProof.Test262.TypedArrayConcreteComposition
