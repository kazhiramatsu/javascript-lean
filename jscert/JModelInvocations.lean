import JModelFiles
import FlowClassReturnFile
import FlowClassBindingsFile
import FlowClassPrivateEvalFile
import FlowArgumentCallsFile
import FlowAsyncReturnedFile
import FlowAsyncYieldStarFile
import FlowGeneratorMethodFile
import FlowIntrinsicVerifyFile
import FlowIntrinsicIntegrityFile
import FlowIntrinsicPresenceFile
import FlowOwnCheckFile
import FlowTemporalTypesFile

/-!
Keep method identity checks, callback arguments, suspended generators and
failure effects bound to their effective Script. The direct eval profile
also checks the nested text with the surrounding private environment.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem constructor_return :
    Classes.Derived.Pass mode src ↔
      Accepted sys s Classes.Derived.lexAll Classes.Derived.parse mode src
        Classes.ReturnFlow.Success := by
  rw [accepted_iff, ← Classes.ReturnFlow.pass_iff]
  rfl

theorem class_binding :
    ClassBindings.Pass mode src ↔
      Accepted sys s ClassBindings.lexAll ClassBindings.parse mode src
        ClassBindings.BindingFlow.Success := by
  rw [accepted_iff, ← ClassBindings.BindingFlow.pass_iff]
  rfl

theorem arguments_flow {asyncFlag} :
    ArgumentCalls.Pass asyncFlag mode src ↔
      Accepted sys s ArgumentCalls.lexAll ArgumentCalls.parse mode src
        (fun p => ArgumentCallsComposition.Success p asyncFlag) := by
  rw [accepted_iff, ← ArgumentCallsComposition.pass_iff]
  rfl

theorem async_returned :
    AsyncReturned.Pass mode src ↔
      Accepted sys s AsyncReturned.lexAll AsyncReturned.parse mode src
        AsyncReturnedComposition.Success := by
  rw [accepted_iff, ← AsyncReturnedComposition.pass_iff]
  rfl

theorem async_yield_star :
    AsyncYieldStar.Pass mode src ↔
      Accepted sys s AsyncYieldStar.lexAll AsyncYieldStar.parse mode src
        AsyncYieldStarComposition.Success := by
  rw [accepted_iff, ← AsyncYieldStarComposition.pass_iff]
  rfl

theorem method_generator :
    GeneratorMethod.Pass mode src ↔
      Accepted sys s GeneratorMethod.lexAll GeneratorMethod.parse mode src
        (GeneratorMethodComposition.Success mode) := by
  rw [accepted_iff, ← GeneratorMethodComposition.pass_iff]
  rfl

theorem intrinsic_verify :
    IntrinsicVerify.Pass mode src ↔
      Accepted sys s IntrinsicVerify.lexAll IntrinsicVerify.parse mode src
        IntrinsicVerifyComposition.Success := by
  rw [accepted_iff, ← IntrinsicVerifyComposition.pass_iff]
  rfl

theorem intrinsic_integrity :
    IntrinsicIntegrity.Pass mode src ↔
      Accepted sys s IntrinsicIntegrity.lexAll IntrinsicIntegrity.parse mode src
        IntrinsicIntegrityComposition.Success := by
  rw [accepted_iff, ← IntrinsicIntegrityComposition.pass_iff]
  rfl

theorem intrinsic_presence :
    IntrinsicPresence.Pass mode src ↔
      Accepted sys s IntrinsicPresence.lexAll IntrinsicPresence.parse mode src
        IntrinsicPresenceComposition.Success := by
  rw [accepted_iff, ← IntrinsicPresenceComposition.pass_iff]
  rfl

theorem own_check :
    OwnCheck.Pass mode src ↔
      Accepted sys s OwnCheck.lexAll OwnCheck.parse mode src
        OwnCheckComposition.Success := by
  rw [accepted_iff, ← OwnCheckComposition.pass_iff]
  rfl

theorem temporal_types :
    TemporalTypes.Pass mode src ↔
      Accepted sys s TemporalTypes.lexAll TemporalTypes.parse mode src
        (TemporalTypesComposition.File mode) := by
  rw [accepted_iff, ← TemporalTypesComposition.pass_iff]
  rfl

theorem private_eval :
    Classes.PrivateEval.Pass mode src ↔
      Accepted sys s Classes.PrivateEval.lexAll Classes.PrivateEval.Read.raw mode src
        (fun p => Classes.PrivateEval.Read.inner p.marker p.params p.code.text = some p.code ∧
          ∃ events t, Classes.PrivateEval.DirectFlow.Execution p events t) := by
  rw [accepted_iff, ← Classes.PrivateEval.DirectFlow.pass_iff]
  constructor
  · rintro ⟨ts,p,events,t,lexed,parsed,inner,ran⟩
    exact ⟨ts,p,lexed,parsed,inner,events,t,ran⟩
  · rintro ⟨ts,p,lexed,parsed,inner,events,t,ran⟩
    exact ⟨ts,p,events,t,lexed,parsed,inner,ran⟩

theorem binding_checked :
    ClassBindings.BindingFlow.CheckedPass mode src ↔
      Accepted sys s ClassBindings.lexAll ClassBindings.parse mode src
        ClassBindings.BindingFlow.CheckedSuccess := by
  rw [accepted_iff]
  rfl

end JsProof.JSCert.Registered.Files
