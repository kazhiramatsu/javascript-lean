import FlowClassLineage
import FlowClassConfirm
import FlowLinearIsolate
import Test262MethodCatch

/-! Use the fresh realm's native TypeError and local harness prototypes to implement each catch test. Run the same checks in private error storage after any failed construction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MethodFacts.HandlerFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms Code)
open Flow.PrototypeGraph (contains contains_effect)
open Flow.OrdinaryAccess (Dispatches)
variable {W : Type}

def inspect (ctor : ObjectId) : Code (Heap Unit) Bool :=
  (Flow.OrdinaryAccess.get Flow.ObjectWrapper.reject ctor prototypeKey (.object ctor) 1).bind fun
  | .normal (.object parent) => contains 6 parent
  | _ => .blocked "expected a constructor prototype"

theorem inspect_effect {ctor proto yes} (ok : Instance ctor proto yes) :
    effect (inspect ctor) errors = some (yes,errors) := by
  let reject : Calls Unit := fun _ _ _ h => (.typeError,h)
  have denied : Dispatches machine Flow.ObjectWrapper.reject reject := by
    intro fn v args
    exact Flow.Effect.Implements.done _
  have read := (Flow.OrdinaryAccess.get_iff denied ..).mpr
    (Objects.get_iff.mp (ok.1 reject))
  rw [inspect,sequence,Flow.Linear.runs_iff.mp read]
  change effect (contains 6 proto) errors = _
  rw [contains_effect,ok.2];rfl

def catches : Handler → Code W Unit
  | .native expected =>
    (Flow.Linear.isolate errors (inspect 4)).bind fun hit => expectTrue (decide (hit.1 = expected))
  | .rethrowHarness =>
    (Flow.Linear.isolate errors (inspect 5)).bind fun hit => expectTrue (!hit.1)

theorem catches_iff {handler} {h t : W} :
    Runs machine (catches handler) h () t ↔ handler.Passed ∧ t = h := by
  have checks : Confirms h (catches handler) handler.check := by
    cases handler with
    | native expected =>
      rw [Confirms,catches,sequence,Flow.Linear.isolate_eq,inspect_effect native_instance]
      cases expected <;> rfl
    | rethrowHarness =>
      rw [Confirms,catches,sequence,Flow.Linear.isolate_eq,inspect_effect separate_instance]
      rfl
  rw [checks.run]
  constructor
  · exact fun pair => ⟨caught pair.1,pair.2⟩
  rintro ⟨ok,same⟩
  refine ⟨?_,same⟩
  cases handler with
  | rethrowHarness => rfl
  | native expected =>
    have found : Instance 4 2 expected := ok
    exact Option.some.inj (found.2.symm.trans native_instance.2)

end JsProof.Test262.MethodFacts.HandlerFlow
