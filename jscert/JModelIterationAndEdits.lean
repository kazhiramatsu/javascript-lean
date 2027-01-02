import JModelFiles
import FlowForOfLiveFile
import FlowForOfArgumentsFile
import FlowForOfArrayFile
import FlowForOfAssignFile
import FlowForOfResizeFile
import FlowClassStringSplitProbeFile
import FlowClassRegExpKindFile
import FlowClassRegExpBirthFile
import FlowClassRegExpHierarchyFile
import FlowTypedTransformFile
import FlowTypedFilterOrderFile
import FlowTypedFilterCutFile
import FlowTypedWithFile
import FlowTypedWithEditFile
import FlowTypedWithResizeFile

/-!
The receiver and iteration cases retain the original parser and scope.
The observed result includes the last live cursor and all buffer edits.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem for_of_live :
    ForOf.Live.Pass mode src ↔
      Accepted sys s ForOf.Live.lex ForOf.Live.read mode src
        (fun p => ∃ xs t, AnnexEvalComposition.Trace (ForOfLiveComposition.scriptBody p) () (xs,t) ()) := by
  rw [accepted_iff, ← ForOfLiveComposition.pass_iff]
  constructor
  · rintro ⟨ts,p,xs,t,lex,read,trace⟩
    exact ⟨ts,p,lex,read,xs,t,trace⟩
  · rintro ⟨ts,p,lex,read,xs,t,trace⟩
    exact ⟨ts,p,xs,t,lex,read,trace⟩

theorem for_of_arguments :
    ForOf.Arguments.Pass src ↔
      Accepted sys s ForOf.Arguments.lex ForOf.Arguments.read false src
        ForOfArgumentsComposition.Observed := by
  rw [accepted_iff, ← ForOfArgumentsComposition.pass_iff]
  rfl

theorem string_split_probe :
    StringSplitProbe.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringSplitProbe.parse mode src
        StringSplitProbe.ProbeFlow.Complete := by
  rw [← StringSplitProbe.ProbeFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_kind :
    RegExpKind.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpKind.parse mode src
        RegExpKind.KindFlow.Complete := by
  rw [← RegExpKind.KindFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_birth :
    RegExpBirth.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpBirth.parse mode src
        RegExpBirth.BirthFlow.Complete := by
  rw [← RegExpBirth.BirthFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_hierarchy :
    RegExpHierarchy.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpHierarchy.parse mode src
        RegExpHierarchy.HierarchyFlow.Complete := by
  rw [← RegExpHierarchy.HierarchyFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem for_of_array :
    ForOf.Sparse.Pass mode src ↔
      Accepted sys s ForOf.lexAll ForOf.Sparse.read mode src
        ForOfArrayComposition.Observed := by
  rw [accepted_iff, ← ForOfArrayComposition.pass_iff]
  rfl

theorem for_of_target :
    ForOf.Target.Pass mode src ↔
      Accepted sys s ForOf.Target.lex ForOf.Target.read mode src
        (fun p => AnnexEvalComposition.Trace (ForOfAssignComposition.scriptBody p) () () ()) := by
  rw [accepted_iff, ← ForOfAssignComposition.pass_iff]
  rfl

theorem for_of_resize :
    ForOf.Resize.Pass mode src ↔
      Accepted sys s ForOf.Resize.lex ForOf.Resize.parse mode src
        ForOfResizeComposition.Observed := by
  rw [accepted_iff, ← ForOfResizeComposition.pass_iff]
  rfl

theorem typed_transform {area : TypedTransform.Area} :
    TypedTransform.Pass area mode src ↔
      Accepted sys s TypedTransform.lexAll (TypedTransform.parse area) mode src
        (TypedTransformComposition.Checked area) := by
  rw [accepted_iff, ← TypedTransformComposition.pass_iff]
  rfl

theorem typed_filter_cut {area : TypedFilterCut.Area} :
    TypedFilterCut.Pass area mode src ↔
      Accepted sys s TypedFilterCut.lexAll (TypedFilterCut.parse area) mode src
        (TypedFilterCutComposition.Checked area) := by
  rw [accepted_iff, ← TypedFilterCutComposition.pass_iff]
  rfl

theorem typed_with {area : TypedWith.Area} :
    TypedWith.Pass area mode src ↔
      Accepted sys s TypedWith.lexAll (TypedWith.parse area) mode src
        (TypedWithComposition.Checked area) := by
  rw [accepted_iff, ← TypedWithComposition.pass_iff]
  rfl

theorem typed_with_resize {area : TypedWithResize.Profile} :
    TypedWithResize.Pass area mode src ↔
      Accepted sys s TypedWithResize.lexAll (TypedWithResize.parse area) mode src
        (TypedWithResizeComposition.Checked area) := by
  rw [accepted_iff, ← TypedWithResizeComposition.pass_iff]
  rfl

theorem typed_filter_order :
    TypedFilterOrder.Pass mode src ↔
      Accepted sys s TypedFilterOrder.lexAll TypedFilterOrder.parse mode src
        TypedFilterOrderComposition.Checked := by
  rw [accepted_iff, ← TypedFilterOrderComposition.pass_iff]
  rfl

theorem typed_with_edit :
    TypedWithEdit.Pass mode src ↔
      Accepted sys s TypedWithEdit.lexAll TypedWithEdit.parse mode src
        TypedWithEditComposition.Checked := by
  rw [accepted_iff, ← TypedWithEditComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
