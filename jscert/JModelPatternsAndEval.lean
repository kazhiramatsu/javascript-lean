import JModelFiles
import FlowEvalSyntaxFile
import FlowEvalStrictnessFile
import FlowEvalScopesFile
import FlowEvalPreflightFile
import FlowAnnexLocalFile
import FlowClassStringPatternSearchFile
import FlowClassStringPatternMatchFile
import FlowClassStringPatternCursorFile
import FlowClassStringPatternTemplateFile
import FlowClassStringPatternCallbackFile
import FlowTypedWindowAliasFile
import FlowTypedJoinFile
import FlowTypedJoinDetachFile
import FlowTypedJoinGrowthFile
import FlowTypedJoinOnceFile
import FlowTypedWindowDiffFile
import FlowTypedSliceDetachFile
import FlowTypedSubDetachFile
import FlowTypedSliceAliasFile
import FlowTypedSliceCastFile

/-!
Mode selection still guards each eval body. The nested declaration
difference retains both the base script and the disputed observation.
The pattern projections use the pinned Pass, while the match and cursor
file replays separately establish the stricter CheckedPass.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem annex_nested :
    AnnexLocal.Contrast.Diverges src ↔
      Accepted sys s AnnexLocal.lex AnnexLocal.parse false src
        (AnnexLocalComposition.Verified false) ∧
      ∃ ts p a b, LexedWith AnnexLocal.lex false src ts ∧
        AnnexLocal.readProgram ts = some (p,[]) ∧ p.topic = .enclosed a b ∧
        p.expected.map AnnexEval.Literal.value = [GeneratorMeta.num a] ∧
        AnnexLocalComposition.differs a b := by
  rw [accepted_iff, ← AnnexLocalComposition.diverges_iff, AnnexLocalComposition.Diverges,
    AnnexLocalComposition.Pass, and_iff_right rfl]

theorem eval_strictness {m : FunctionAccess.Mode} :
    EvalStrictness.Pass m mode src ↔
      m.includes mode = true ∧
      Accepted sys s EvalStrictness.lex (EvalStrictness.read m) mode src
        (fun p => ∀ caller, m.includes caller = true → EvalStrictnessComposition.Observed caller p.test) := by
  rw [accepted_iff, ← EvalStrictnessComposition.pass_iff]
  rfl

theorem eval_scopes {m : FunctionAccess.Mode} :
    EvalScopes.Pass m mode src ↔
      m.includes mode = true ∧
      Accepted sys s EvalScopes.lex (EvalScopes.read m) mode src
        (fun p => ∀ caller, m.includes caller = true → EvalScopesComposition.Observed caller p.test) := by
  rw [accepted_iff, ← EvalScopesComposition.pass_iff]
  rfl

theorem eval_preflight {m : FunctionAccess.Mode} :
    EvalPreflight.Pass m mode src ↔
      m.includes mode = true ∧
      Accepted sys s EvalPreflight.lex (EvalPreflight.read m) mode src
        (fun p => ∀ caller, m.includes caller = true → EvalPreflightComposition.Observed caller p.test) := by
  rw [accepted_iff, ← EvalPreflightComposition.pass_iff]
  rfl

theorem string_pattern_match :
    StringPatternMatch.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringPatternMatch.parse mode src
        StringPatternMatch.MatchFlow.Complete := by
  rw [← StringPatternMatch.MatchFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_pattern_cursor :
    StringPatternCursor.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringPatternCursor.parse mode src
        StringPatternCursor.CursorFlow.Complete := by
  rw [← StringPatternCursor.CursorFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_pattern_template :
    StringPatternTemplate.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringPatternTemplate.parse mode src
        StringPatternTemplate.TemplateFlow.Complete := by
  rw [← StringPatternTemplate.TemplateFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_pattern_callback :
    StringPatternCallback.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringPatternCallback.parse mode src
        StringPatternCallback.CallbackFlow.Complete := by
  rw [← StringPatternCallback.CallbackFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem eval_syntax :
    EvalSyntax.Pass mode src ↔
      Accepted sys s EvalSyntax.lex EvalSyntax.parse mode src
        EvalSyntaxComposition.Observed := by
  rw [accepted_iff, ← EvalSyntaxComposition.pass_iff]
  rfl

theorem string_pattern_search :
    StringPatternSearch.Pass mode src ↔
      Accepted sys s StringPatternSearch.lexAll StringPatternSearch.parse mode src
        StringPatternSearch.SearchFlow.Complete := by
  rw [accepted_iff, ← StringPatternSearch.SearchFlow.pass_iff]
  rfl

theorem typed_join :
    TypedJoin.Pass mode src ↔
      Accepted sys s TypedJoin.lexAll TypedJoin.parse mode src
        TypedJoinComposition.Checked := by
  rw [accepted_iff, ← TypedJoinComposition.pass_iff]
  rfl

theorem typed_join_detach :
    TypedJoinDetach.Pass mode src ↔
      Accepted sys s TypedJoinDetach.lexAll TypedJoinDetach.parse mode src
        TypedJoinDetachComposition.Checked := by
  rw [accepted_iff, ← TypedJoinDetachComposition.pass_iff]
  rfl

theorem typed_join_growth :
    TypedJoinGrowth.Pass mode src ↔
      Accepted sys s TypedJoinGrowth.lexAll TypedJoinGrowth.parse mode src
        TypedJoinGrowthComposition.Checked := by
  rw [accepted_iff, ← TypedJoinGrowthComposition.pass_iff]
  rfl

theorem typed_join_once :
    TypedJoinOnce.Pass mode src ↔
      Accepted sys s TypedJoinOnce.lexAll TypedJoinOnce.parse mode src
        TypedJoinOnceComposition.Checked := by
  rw [accepted_iff, ← TypedJoinOnceComposition.pass_iff]
  rfl

theorem typed_window_diff :
    TypedWindowDiff.Pass mode src ↔
      Accepted sys s TypedWindowDiff.lexAll TypedWindowDiff.parse mode src
        TypedWindowDiffComposition.Checked := by
  rw [accepted_iff, ← TypedWindowDiffComposition.pass_iff]
  rfl

theorem typed_slice_detach :
    TypedSliceDetach.Pass mode src ↔
      Accepted sys s TypedSliceDetach.lexAll TypedSliceDetach.parse mode src
        TypedSliceDetachComposition.Checked := by
  rw [accepted_iff, ← TypedSliceDetachComposition.pass_iff]
  rfl

theorem typed_sub_detach :
    TypedSubDetach.Pass mode src ↔
      Accepted sys s TypedSubDetach.lexAll TypedSubDetach.parse mode src
        TypedSubDetachComposition.Checked := by
  rw [accepted_iff, ← TypedSubDetachComposition.pass_iff]
  rfl

theorem typed_slice_alias :
    TypedSliceAlias.Pass mode src ↔
      Accepted sys s TypedSliceAlias.lexAll TypedSliceAlias.parse mode src
        TypedSliceAliasComposition.Checked := by
  rw [accepted_iff, ← TypedSliceAliasComposition.pass_iff]
  rfl

theorem typed_slice_cast :
    TypedSliceCast.Pass mode src ↔
      Accepted sys s TypedSliceCast.lexAll TypedSliceCast.parse mode src
        TypedSliceCastComposition.Checked := by
  rw [accepted_iff, ← TypedSliceCastComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
