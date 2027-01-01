import JModelFiles
import FlowClassAccessorFile
import FlowClassPoisonFile
import FlowClassProxyOriginFile
import FlowClassBoxFile
import FlowAsyncPromiseInputsFile
import FlowAsyncPromiseMixedFile
import FlowAsyncPromiseDispatchFile

/-!
Accessor and proxy programs retain the original receiver and realm.
Promise registrations and observers share the FIFO trace of the input.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem accessor_keys :
    ClassAccessorKeys.Pass mode src ↔
      Accepted sys s ClassAccessorKeys.lexAll ClassAccessorKeys.parse mode src
        (fun p => ∃ t, ClassAccessorKeys.AccessorFlow.Executed p t) := by
  rw [← ClassAccessorKeys.AccessorFlow.pass_iff]
  exact execution

theorem super_poison :
    SuperPoison.Pass mode src ↔
      Accepted sys s SuperPoison.lexAll SuperPoison.parse mode src
        (fun p => ∀ annex, ∃ t, SuperPoison.PoisonFlow.Executed annex p t) := by
  rw [accepted_iff, ← SuperPoison.PoisonFlow.pass_iff]
  rfl

theorem proxy_origin {hosts} :
    ProxyOrigin.Pass hosts mode src ↔
      Accepted sys s ProxyOrigin.lexAll ProxyOrigin.parse mode src
        (fun p => ProxyOrigin.OriginFlow.Success p hosts) := by
  rw [accepted_iff, ← ProxyOrigin.OriginFlow.pass_iff]
  rfl

theorem object_box :
    ObjectBox.Pass mode src ↔
      Accepted sys s ObjectBox.lexAll ObjectBox.parse mode src
        (fun p => ∃ t, p.interesting = true ∧ ObjectBox.BoxFlow.Executed p t) := by
  rw [← ObjectBox.BoxFlow.pass_iff]
  exact execution

theorem async_promise_inputs {helpers} :
    AsyncPromiseInputs.Pass helpers mode src ↔
      Accepted sys s AsyncPromiseInputs.lexAll (AsyncPromiseInputs.parse helpers) mode src
        (fun p => ∃ t, AsyncPromiseInputsComposition.Trace p t) := by
  rw [← AsyncPromiseInputsComposition.pass_iff]
  exact execution

theorem async_promise_mixed {helpers} :
    AsyncPromiseMixed.Pass helpers mode src ↔
      Accepted sys s AsyncPromiseMixed.lexAll (AsyncPromiseMixed.parse helpers) mode src
        (fun p => ∃ t, AsyncPromiseMixedComposition.Trace p t) := by
  rw [← AsyncPromiseMixedComposition.pass_iff]
  exact execution

theorem async_promise_dispatch :
    AsyncPromiseDispatch.Pass mode src ↔
      Accepted sys s AsyncPromiseDispatch.lexAll AsyncPromiseDispatch.parse mode src
        (fun p => ∃ t, AsyncPromiseDispatchComposition.Trace p t) := by
  rw [← AsyncPromiseDispatchComposition.pass_iff]
  exact execution

end JsProof.JSCert.Registered.Files
