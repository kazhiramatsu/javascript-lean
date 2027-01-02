import JModelFiles
import JModelNumbers
import FlowTryDeleteFile
import FlowTryWithFile
import FlowErrorFamilyFile
import FlowClassRegExpDotFile
import FlowClassRegExpPointFile
import FlowClassRegExpCellFile
import FlowClassRegExpSetFiles
import FlowArrayFromCopyFile
import FlowTypedSortStableFile
import FlowArrayFromMapFile
import FlowArrayFromBuildFile

/-!
Preserve the language selected by each pattern script, the helper
required by a source, and the callback state in Array.from.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem try_delete :
    TryDelete.Pass mode src ↔
      mode = false ∧ Accepted sys s TryDelete.lex TryDelete.parse mode src
        TryDeleteComposition.Observed := by
  rw [accepted_iff, ← TryDeleteComposition.pass_iff]
  rfl

theorem try_with :
    TryWith.Pass mode src ↔
      mode = false ∧ Accepted sys s TryWith.lex TryWith.parse mode src
        TryWithComposition.Observed := by
  rw [accepted_iff, ← TryWithComposition.pass_iff]
  rfl

theorem reg_exp_dot :
    RegExpDot.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpDot.parse mode src
        RegExpDot.DotFlow.Complete := by
  rw [← RegExpDot.DotFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_point :
    RegExpPoint.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpDelimiterScan.lexCut a b) RegExpPoint.parse mode src
        RegExpPoint.PointFlow.Complete := by
  rw [← RegExpPoint.PointFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_cell :
    RegExpCell.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpSetScan.lexCut a b) RegExpCell.parse mode src
        RegExpCell.CellFlow.Complete := by
  rw [← RegExpCell.CellFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_code_point :
    RegExpCodePoint.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpSetScan.lexCut a b) (RegExpSetSite.parse RegExpCodePoint.language)
        mode src (RegExpSetSite.SiteFlow.Complete RegExpCodePoint.language
          RegExpSetSite.SiteFlow.codePoint) := by
  rw [← RegExpSetSite.SiteFlow.codePoint_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_set_alias :
    RegExpSetAlias.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpSetScan.lexCut a b) (RegExpSetSite.parse RegExpSetAlias.language)
        mode src (RegExpSetSite.SiteFlow.Complete RegExpSetAlias.language
          (Flow.PatternActions.propertyRun RegExpCursor.CursorFlow.methods RegExpSteps.ops)) := by
  rw [← RegExpSetSite.SiteFlow.alias_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_link :
    RegExpLink.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpSetScan.lexCut a b) (RegExpSetSite.parse RegExpLink.language)
        mode src (RegExpSetSite.SiteFlow.Complete RegExpLink.language
          (Flow.PatternActions.linked RegExpCursor.CursorFlow.methods RegExpSteps.ops)) := by
  rw [← RegExpSetSite.SiteFlow.link_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem error_family {helpers : ErrorFamily.Helpers} :
    ErrorFamily.Pass helpers mode src ↔
      Accepted sys s ErrorFamily.lexAll ErrorFamily.parse mode src
        (fun p => ErrorFamilyComposition.Success p helpers) := by
  rw [accepted_iff, ← ErrorFamilyComposition.pass_iff]
  rfl

theorem iterator_build {helpers : Bool} :
    IteratorBuild.Pass helpers mode src ↔
      Accepted sys s IteratorBuild.lexAll IteratorBuild.parse mode src
        (fun p => p.helper = helpers ∧ ∃ t, Flow.VM.Trace Flow.Linear.expansion
          (Flow.VM.start (IteratorBuildComposition.execute p) ()) (Flow.VM.start (.done t) ())) := by
  rw [accepted_iff, ← IteratorBuildComposition.pass_iff]
  rfl

theorem array_from_copy :
    IteratorCopy.Pass mode src ↔
      Accepted sys s IteratorCopy.lexAll IteratorCopy.parse mode src
        IteratorCopyComposition.Checked := by
  rw [accepted_iff, ← IteratorCopyComposition.pass_iff]
  rfl

/-- The comparator uses division followed by bitwise OR. Preserve the
    intermediate option even for numbers outside the sample range. -/
theorem stable_sort_term (x : Values.Number) :
    (do
      let q ← Compound.BinaryArithmetic.run x (.ofNat 4) .div
      Compound.BinaryArithmetic.run q (.ofNat 0) .bor) = TypedSortStable.term x := by
  have after (v : Option Values.Number) :
      (do
        let q ← v
        Compound.BinaryArithmetic.run q (.ofNat 0) .bor) =
      (do
        let q ← v
        Compound.ArithmeticNumber.run q (.ofNat 0) .bor) := by
    cases v with
    | none => exact (rfl : (none : Option Values.Number) = none)
    | some q => exact Numbers.binary q (.ofNat 0) .bor
  rw [Numbers.binary x]
  exact after _

theorem typed_sort_stable :
    TypedSortStable.Pass mode src ↔
      Accepted sys s TypedSortStable.lexAll TypedSortStable.parse mode src
        TypedSortStableComposition.Checked := by
  rw [accepted_iff, ← TypedSortStableComposition.pass_iff]
  rfl

theorem iterator_map :
    IteratorMap.Pass mode src ↔
      Accepted sys s IteratorMap.lexAll IteratorMap.parse mode src
        (fun p => ∃ t, DataViewFlow.Trace (IteratorMapComposition.execute mode p)
          (IteratorMap.initial p.body) () t) := by
  rw [← IteratorMapComposition.pass_iff]
  exact execution

end JsProof.JSCert.Registered.Files
