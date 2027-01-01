import JModelFiles
import FlowClassSymbolMethodFile
import FlowAsyncIteratorThenableFile
import FlowAsyncIteratorCopyFile
import FlowAsyncIteratorObserveFile
import FlowTemporalWrongFile

/-!
Preserve the request variant and the assertion's reactions for
thenable and copy scenarios. Lookup of the receiver uses the
existing registry cut. The Temporal trace retains the failure path.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem symbol_method :
    SymbolMethod.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewNumericScan.lexCut a b) SymbolMethod.parse mode src
        SymbolMethod.MethodFlow.Success := by
  rw [← SymbolMethod.MethodFlow.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => accepted_iff.symm

theorem iterator_thenable {kind} :
    AsyncIteratorThenable.Pass kind mode src ↔
      Accepted sys s AsyncIteratorThenable.lexAll AsyncIteratorThenable.parse mode src
        (fun p => ∃ t, AsyncIteratorThenableComposition.Response kind p t) := by
  rw [← AsyncIteratorThenableComposition.pass_iff]
  exact execution

theorem iterator_copy {reversed} :
    AsyncIteratorCopy.Pass reversed mode src ↔
      Accepted sys s AsyncIteratorCopy.lexAll AsyncIteratorCopy.parse mode src
        (fun p => ∃ t, AsyncIteratorCopyComposition.Response reversed p t) := by
  rw [← AsyncIteratorCopyComposition.pass_iff]
  exact execution

theorem iterator_observe :
    AsyncIteratorObserve.Pass mode src ↔
      Accepted sys s AsyncIteratorObserve.lexAll AsyncIteratorObserve.parse mode src
        (fun p => ∃ t, AsyncIteratorObserveComposition.Trace p t) := by
  rw [← AsyncIteratorObserveComposition.pass_iff]
  exact execution

theorem temporal_wrong :
    TemporalWrong.Pass mode src ↔
      Accepted sys s TemporalWrong.lexAll TemporalWrong.parse mode src
        (TemporalWrongComposition.File mode) := by
  rw [accepted_iff, ← TemporalWrongComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
