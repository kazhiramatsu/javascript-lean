import JModelAnnexAndTransfers
import FlowAnnexScriptFile
import FlowAnnexGlobalFile
import FlowAnnexPropertyFile
import FlowAnnexParameterFile
import FlowAnnexClosureFile
import FlowAnnexOverwriteFile
import FlowAnnexCaptureFile
import FlowClassStringRegExpFile
import FlowClassRegExpSubstitutionFile
import FlowClassRegExpResultFile
import FlowClassRegExpQueryFile
import FlowClassRegExpMatchesFile
import FlowTypedSetResizeFile
import FlowTypedSetCastResizeFile
import FlowTypedSetRetryFile
import FlowTypedSetSameResizeFile

/-!
The non-strict Script restriction is preserved. RegExp methods retain
match collection, all observable calls and the eventual replacement.
Resizable transfers pass the precise source and buffer histories.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem annex_script {flag} :
    AnnexScript.Pass flag mode src ↔ mode = false ∧
      Accepted sys s AnnexScript.lex AnnexScript.parse mode src
        (AnnexScriptComposition.Verified flag) := by
  rw [accepted_iff, ← AnnexScriptComposition.pass_iff]
  rfl

theorem annex_global {flag} :
    AnnexGlobal.Pass flag mode src ↔ mode = false ∧
      Accepted sys s AnnexGlobal.lex AnnexGlobal.parse mode src
        (AnnexGlobalComposition.Accepted flag) := by
  rw [accepted_iff, ← AnnexGlobalComposition.pass_iff]
  rfl

theorem annex_property :
    AnnexProperty.Pass mode src ↔ mode = false ∧
      Accepted sys s AnnexProperty.lex AnnexProperty.parse mode src
        AnnexPropertyComposition.Observed := by
  rw [accepted_iff, ← AnnexPropertyComposition.pass_iff]
  rfl

theorem annex_parameter :
    AnnexParameter.Pass mode src ↔ mode = false ∧
      Accepted sys s AnnexParameter.lex AnnexParameter.parse mode src
        AnnexParameterComposition.Observed := by
  rw [accepted_iff, ← AnnexParameterComposition.pass_iff]
  rfl

theorem annex_closure :
    AnnexClosure.Pass mode src ↔ mode = false ∧
      Accepted sys s AnnexClosure.lex AnnexClosure.parse mode src
        AnnexClosureComposition.Observed := by
  rw [accepted_iff, ← AnnexClosureComposition.pass_iff]
  rfl

theorem annex_overwrite :
    AnnexOverwrite.Pass mode src ↔ mode = false ∧
      Accepted sys s AnnexOverwrite.lex AnnexOverwrite.parse mode src
        AnnexOverwriteComposition.Observed := by
  rw [accepted_iff, ← AnnexOverwriteComposition.pass_iff]
  rfl

theorem annex_capture :
    AnnexCapture.Pass mode src ↔ mode = false ∧
      Accepted sys s AnnexCapture.lex AnnexCapture.parse mode src
        AnnexCaptureComposition.Observed := by
  rw [accepted_iff, ← AnnexCaptureComposition.pass_iff]
  rfl

theorem string_reg_exp :
    StringRegExp.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringRegExpScan.lexCut a b) StringRegExp.parse mode src
        StringRegExp.RegExpFlow.Complete := by
  rw [← StringRegExp.RegExpFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_substitution :
    RegExpSubstitution.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpSubstitution.parse mode src
        RegExpSubstitution.SubstitutionFlow.Complete := by
  rw [← RegExpSubstitution.SubstitutionFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_result :
    RegExpResult.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpResult.parse mode src
        RegExpResult.ResultFlow.Complete := by
  rw [← RegExpResult.ResultFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_query :
    RegExpQuery.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpQuery.parse mode src
        RegExpQuery.QueryFlow.Complete := by
  rw [← RegExpQuery.QueryFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_matches :
    RegExpMatches.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpMatches.parse mode src
        RegExpMatches.MatchesFlow.Complete := by
  rw [← RegExpMatches.MatchesFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem typed_set_resize :
    TypedSetResize.Staged.Pass mode src ↔
      groupedSource sys s TypedSetResize.read TypedSetResize.grouped mode src
        TypedSetResizeComposition.Checked := by
  rw [grouped_source_iff, ← TypedSetResizeComposition.pass_iff]
  rfl

theorem typed_set_cast_resize :
    TypedSetCastResize.Pass mode src ↔
      Accepted sys s TypedSetCastResize.lexAll TypedSetCastResize.parse mode src
        TypedSetCastResizeComposition.Checked := by
  rw [accepted_iff, ← TypedSetCastResizeComposition.pass_iff]
  rfl

theorem typed_set_retry :
    TypedSetRetry.Pass mode src ↔
      Accepted sys s TypedSetRetry.lexAll TypedSetRetry.parse mode src
        TypedSetRetryComposition.Checked := by
  rw [accepted_iff, ← TypedSetRetryComposition.pass_iff]
  rfl

theorem typed_set_same_resize {diagnostic} :
    TypedSetSameResize.Pass diagnostic mode src ↔
      Accepted sys s TypedSetSameResize.lexAll TypedSetSameResize.parse mode src
        (TypedSetSameResizeComposition.Checked diagnostic) := by
  rw [accepted_iff, ← TypedSetSameResizeComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
