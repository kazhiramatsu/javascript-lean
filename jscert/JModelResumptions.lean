import JModelFiles
import FlowClassBorrowFile
import FlowGeneratorControlFile
import FlowAsyncEvalParamsFile
import FlowTemporalFutureFile

/-!
Retain both lexing cuts for borrowed methods. Preserve the sloppy-mode
gate and quantify over the initial global binding for parameter eval.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem boxed_method :
    BoxedMethod.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewNumericScan.lexCut a b) BoxedMethod.parse mode src
        (fun p => p.isEmpty = false ∧ BoxedMethod.MethodFlow.Executed p) := by
  rw [← BoxedMethod.MethodFlow.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => accepted_iff.symm

theorem async_eval_parameters {promise} :
    AsyncEvalParams.Pass promise mode src ↔
      mode = false ∧ Accepted sys s AsyncEvalParams.lexAll (AsyncEvalParams.parse promise) mode src
        (fun p => ∀ old, AsyncEvalParamsComposition.Success p old) := by
  rw [accepted_iff, ← AsyncEvalParamsComposition.pass_iff]
  rfl

theorem generator_control :
    GeneratorControl.Pass mode src ↔
      Accepted sys s GeneratorControl.lexAll GeneratorControl.parse mode src
        (fun p => ∃ t, GeneratorControlComposition.Trace p t) := by
  rw [← GeneratorControlComposition.pass_iff]
  exact execution

theorem temporal_future :
    TemporalFuture.Pass mode src ↔
      Accepted sys s TemporalFuture.lexAll TemporalFuture.parse mode src
        (TemporalFutureComposition.File mode) := by
  rw [accepted_iff, ← TemporalFutureComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
