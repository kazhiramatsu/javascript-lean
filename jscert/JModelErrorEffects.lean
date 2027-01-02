import JModelFiles
import FlowTryErrorsFile
import FlowErrorRenderFile
import FlowErrorAbruptFile
import FlowErrorIntegrityFile
import FlowErrorBrandFile
import FlowErrorPrototypeFile
import FlowClassRegExpChangeFile
import FlowClassRegExpAliasFile
import FlowClassRegExpDenialFile
import FlowClassRegExpPoisonFile
import FlowArrayFromCellsFile
import FlowArrayFromMutateFile
import FlowArrayFromDDAFile

/-!
Keep the branch and helper choice, callback heap, and coercion order
of error, regular expression and iterator judgments. The existential
lexer cuts remain tied to the effective source for both modes.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem reg_exp_recompile :
    RegExpRecompile.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpRecompile.parse mode src
        RegExpRecompile.ChangeFlow.Complete := by
  rw [← RegExpRecompile.ChangeFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_alias :
    RegExpCompileAlias.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpCompileAlias.parse mode src
        RegExpCompileAlias.AliasFlow.Complete := by
  rw [← RegExpCompileAlias.AliasFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_compile_guard :
    RegExpCompileGuard.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpCompileGuard.parse mode src
        RegExpCompileGuard.GuardFlow.Complete := by
  rw [← RegExpCompileGuard.GuardFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_poison :
    RegExpCompileCoercion.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpCompileCoercion.parse mode src
        RegExpCompileCoercion.PoisonFlow.Complete := by
  rw [← RegExpCompileCoercion.PoisonFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem try_errors :
    TryErrors.Pass mode src ↔
      Accepted sys s TryErrors.lex TryErrors.parse mode src
        TryErrorsComposition.Observed := by
  rw [accepted_iff, ← TryErrorsComposition.pass_iff]
  rfl

theorem error_render :
    ErrorRender.Pass mode src ↔
      Accepted sys s ErrorRender.lex ErrorRender.parse mode src
        ErrorRenderComposition.Observed := by
  rw [accepted_iff, ← ErrorRenderComposition.pass_iff]
  rfl

theorem error_abrupt :
    ErrorAbrupt.Pass mode src ↔
      Accepted sys s ErrorAbrupt.lex ErrorAbrupt.parse mode src
        ErrorAbruptComposition.Observed := by
  rw [accepted_iff, ← ErrorAbruptComposition.pass_iff]
  rfl

theorem error_integrity :
    ErrorIntegrity.Pass mode src ↔
      Accepted sys s ErrorIntegrity.lexAll ErrorIntegrity.parse mode src
        ErrorIntegrityComposition.Verified := by
  rw [accepted_iff, ← ErrorIntegrityComposition.pass_iff]
  rfl

theorem error_identity {profile : ErrorIdentity.Profile} :
    ErrorIdentity.Pass profile mode src ↔
      Accepted sys s ErrorIdentity.lex ErrorIdentity.parse mode src
        (ErrorBrandComposition.Observed profile) := by
  rw [accepted_iff, ← ErrorBrandComposition.pass_iff]
  rfl

theorem error_prototype {helper : Bool} :
    ErrorPrototype.Pass helper mode src ↔
      Accepted sys s ErrorPrototype.lex ErrorPrototype.parse mode src
        (ErrorPrototypeComposition.Observed helper) := by
  rw [accepted_iff, ← ErrorPrototypeComposition.pass_iff]
  rfl

theorem iterator_cells {helpers : Bool} :
    IteratorCells.Pass helpers mode src ↔
      Accepted sys s IteratorCells.lexAll IteratorCells.parse mode src
        (fun p => p.helper = helpers ∧ ∃ t, IteratorCellsComposition.Checked p t) := by
  rw [accepted_iff, ← IteratorCellsComposition.pass_iff]
  rfl

theorem iterator_mutate :
    IteratorMutate.Pass mode src ↔
      Accepted sys s IteratorMutate.lexAll IteratorMutate.parse mode src
        (fun p => ∃ t, IteratorMutateComposition.Checked p t) := by
  rw [← IteratorMutateComposition.pass_iff]
  exact execution

theorem html_dda_from {b : HTMLDDAFrom.Branch} :
    HTMLDDAFrom.Pass b mode src ↔
      Accepted sys s HTMLDDAFrom.lexAll HTMLDDAFrom.parse mode src
        (fun p => p.branch = b ∧ HTMLDDAFromComposition.Checked p) := by
  rw [accepted_iff, ← HTMLDDAFromComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
