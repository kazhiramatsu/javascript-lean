import JModelFiles
import FlowClassSlotFile
import FlowClassArgFile
import FlowModuleAsyncFile
import FlowTemporalTransferFile

/-!
Retain segmentation and the mapped-index trace, including the guards
on default initializers. The asynchronous module parser consumes the
raw module without a Script directive. Preserve its scanned witness.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem module_await :
    ModuleAsync.Pass src ↔
      Accepted sys s ModuleAsync.lexAll ModuleAsync.parse false src
        (fun p => ∃ before last, ModuleAsyncComposition.Trace p before last) := by
  rw [accepted_iff, ← ModuleAsyncComposition.pass_iff]
  constructor
  · rintro ⟨h,b,ts,p,before,last,eq,head,lex,_,read,trace⟩
    exact ⟨ts,p,⟨h,b,eq,head,lex⟩,read,before,last,trace⟩
  · rintro ⟨ts,p,⟨h,b,eq,head,lex⟩,read,before,last,trace⟩
    exact ⟨h,b,ts,p,before,last,eq,head,lex,ModuleAsync.full_source lex,read,trace⟩

theorem zoned_transfer :
    TemporalTransfer.Certified mode src ↔
      Accepted sys s TemporalTransfer.lexAll TemporalTransfer.parse mode src
        (fun p => TemporalTransferComposition.File mode p ∧
          ∃ t, TemporalTransferComposition.Execution mode (TemporalTransfer.Fixture.realm p.method)
            TemporalTransfer.Fixture.endpoints p (TemporalTransfer.Fixture.world p.method) t) := by
  rw [accepted_iff, ← TemporalTransferComposition.certified_iff]
  rfl

theorem mapped_arguments {helper} :
    ArgumentScripts.Pass helper mode src ↔
      Accepted sys s SearchScripts.lexAll ArgumentScripts.parseProgram mode src
        (fun p => ArgumentScripts.admissible p = true ∧
          ∃ t, ArgumentScripts.MapFlow.Invocation mode helper p t) := by
  rw [accepted_iff, ← ArgumentScripts.MapFlow.pass_iff]
  rfl

theorem argument_initializers :
    ArgumentDefaults.Pass mode src ↔
      Accepted sys s ArgumentDefaults.lexAll ArgumentDefaults.parse mode src
        (fun p => p.valid = true ∧ p.safe = true ∧
          ∃ r, ArgumentDefaults.DefaultMapFlow.Traced mode p r) := by
  rw [accepted_iff, ← ArgumentDefaults.DefaultMapFlow.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
