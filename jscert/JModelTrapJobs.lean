import JModelFiles
import FlowClassTrapFrameFile
import FlowAsyncFromFile

/-!
A complete trap trace carries the recorded audit, including receiver
and argument order. The asynchronous flag distinguishes the iterator
driver from the promise returned by the synchronous adapter.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem reflected_call {helper} :
    ProxyCall.Pass helper mode src ↔
      Accepted sys s ProxyCall.lexAll ProxyCall.parse mode src
        (fun p => ∃ es t, ProxyCall.TrapFlow.File p helper es t ∧ ProxyCall.audited es = true) := by
  rw [accepted_iff, ← ProxyCall.TrapFlow.pass_iff]
  constructor
  · rintro ⟨ts,p,es,t,l,r,ran,seen⟩
    exact ⟨ts,p,l,r,es,t,ran,seen⟩
  · rintro ⟨ts,p,l,r,es,t,ran,seen⟩
    exact ⟨ts,p,es,t,l,r,ran,seen⟩

theorem adapter_jobs {asyncFlag} :
    AsyncFromSync.Pass asyncFlag mode src ↔
      Accepted sys s AsyncFromSync.lexAll AsyncFromSync.parse mode src
        (fun p => p.asynchronous = asyncFlag ∧ FromSyncComposition.Passed p) := by
  rw [accepted_iff, ← FromSyncComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
