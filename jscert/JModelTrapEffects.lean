import JModelFiles
import FlowClassTailFile
import FlowClassTrapFile
import FlowAsyncPromiseCapabilityFile
import FlowAsyncPromiseFinallyFile
import FlowAsyncPromisePrototypeFile
import FlowTemporalDurationStringFile

/-!
Resolve each file through the common lexical and parser actions.
The live result of the continuation is the same witness as the
composed creation, proxy, async or duration-string program.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem object_tail {helper} :
    ObjectCreateTail.Pass helper mode src ↔
      Accepted sys s ObjectCreateTail.lexAll ObjectCreateTail.parse mode src
        (fun p => ∃ t, p.relevant helper = true ∧ ObjectCreateTail.TailFlow.Executed helper p t) := by
  rw [← ObjectCreateTail.TailFlow.pass_iff]
  exact execution

theorem proxy_effects :
    ProxyEffects.Pass mode src ↔
      Accepted sys s ProxyEffects.lexAll ProxyEffects.parse mode src
        (fun p => ProxyEffects.EffectsFlow.Success p mode) := by
  rw [accepted_iff, ← ProxyEffects.EffectsFlow.pass_iff]
  rfl

theorem promise_capability :
    AsyncPromiseCapability.Pass mode src ↔
      Accepted sys s AsyncPromiseCapability.lexAll AsyncPromiseCapability.parse mode src
        (fun p => ∃ t, AsyncPromiseCapabilityComposition.Trace p t) := by
  rw [← AsyncPromiseCapabilityComposition.pass_iff]
  exact execution

theorem promise_finally {helpers} :
    AsyncPromiseFinally.Pass helpers mode src ↔
      Accepted sys s AsyncPromiseFinally.lexAll (AsyncPromiseFinally.parse helpers) mode src
        (fun p => ∃ t, AsyncPromiseFinallyComposition.Trace p t) := by
  rw [← AsyncPromiseFinallyComposition.pass_iff]
  exact execution

theorem promise_parent :
    AsyncPromisePrototype.Pass mode src ↔
      Accepted sys s AsyncPromisePrototype.lexAll AsyncPromisePrototype.parse mode src
        (fun p => ∃ t, AsyncPromisePrototypeComposition.Trace p t) := by
  rw [← AsyncPromisePrototypeComposition.pass_iff]
  exact execution

theorem duration_string {helper} :
    TemporalDurationString.Certified helper mode src ↔
      Accepted sys s TemporalDurationString.lexAll TemporalDurationString.parse mode src
        (TemporalDurationStringComposition.File mode helper) := by
  rw [accepted_iff, ← TemporalDurationStringComposition.certified_iff]
  exact ⟨fun p => p.1,TemporalDurationStringComposition.certify⟩

end JsProof.JSCert.Registered.Files
