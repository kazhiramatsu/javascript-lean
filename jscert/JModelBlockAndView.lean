import JModelResizeCommands
import FlowJumpGroupFile
import FlowBlockBindingsFile
import FlowBlockLeaveFile
import FlowBlockMissingFile
import FlowBlockRedeclareFile
import FlowClassRegExpUnicodeScoped
import FlowClassRegExpLegacyFile
import FlowClassRegExpLegacyParts
import FlowClassRegExpAbruptFile
import FlowClassRegExpRejectFile
import FlowResizeSearchFile
import FlowResizeWindowFile
import FlowResizeLengthFile
import FlowResizeProbeFile
import FlowResizeProbeSingleFile
import FlowResizeFloatFile
import FlowResizeFloatTypedFile

/-!
Scope restoration and control transfer, lookups in the regular
expression call frame, and typed views of resized storage. The proof
keeps the source mode of missing declarations and the full ordered
list of probe inputs.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem regexp_unicode_loop :
    RegExpUnicodeLoop.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpGuardScan.lexCut a b) RegExpUnicodeLoop.parse mode src
        RegExpUnicodeLoop.GuardFlow.Complete := by
  rw [← RegExpUnicodeLoop.GuardFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_legacy_match :
    RegExpLegacyMatch.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpLegacyMatch.parse mode src
        RegExpLegacyMatch.FrameFlow.Complete := by
  rw [← RegExpLegacyMatch.FrameFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_legacy_parts :
    RegExpLegacyParts.Pass mode src ↔ ∃ ss,
      Accepted sys s (RegExpModifierParts.lex ss) RegExpLegacyMatch.parse mode src
        RegExpLegacyMatch.FrameFlow.Complete := by
  rw [← RegExpLegacyMatch.FrameFlow.parts_iff]
  exact exists_congr (fun ss => accepted_iff.symm)

theorem regexp_throw :
    RegExpThrow.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpThrow.parse mode src
        RegExpThrow.AbruptFlow.Complete := by
  rw [← RegExpThrow.AbruptFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_match_reject :
    RegExpMatchReject.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpWordScan.lexCut a b) RegExpMatchReject.parse mode src
        RegExpMatchReject.RejectFlow.Complete := by
  rw [← RegExpMatchReject.RejectFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem iterator_search :
    IteratorSearch.Staged.Pass mode src ↔
      ∃ header body items, src = script mode (header ++ body) ∧ headerOK header = true ∧
        (∃ tree, Flow.Runs sys (decodeChunks IteratorSearch.read true tree) s (items,body) s) ∧
        ResizeSearch.Passed items := by
  rw [← ResizeSearch.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr fragments_iff.symm Iff.rfl))

theorem typed_rab_window :
    TypedRABWindow.Staged.Pass mode src ↔
      groupedSource sys s TypedRABWindow.read TypedRABWindow.grouped mode src
        ResizeWindow.Passed := by
  rw [grouped_source_iff, ← ResizeWindow.pass_iff]
  rfl

theorem typed_rab_probe :
    TypedRABProbe.Staged.Pass mode src ↔
      ∃ header body items, src = script mode (header ++ body) ∧ headerOK header = true ∧
        (∃ tree, Flow.Runs sys (decodeChunks TypedRABProbe.read true tree) s (items,body) s) ∧
        ResizeProbe.Passed items := by
  rw [← ResizeProbe.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr fragments_iff.symm Iff.rfl))

theorem jump_group :
    JumpGroup.Pass mode src ↔
      Accepted sys s JumpGroup.lex JumpGroup.parse mode src
        JumpGroupComposition.Observed := by
  rw [accepted_iff, ← JumpGroupComposition.pass_iff]
  rfl

theorem block_bindings :
    BlockBindings.Pass mode src ↔
      Accepted sys s BlockBindings.lex BlockBindings.parse mode src
        BlockBindingsComposition.Observed := by
  rw [accepted_iff, ← BlockBindingsComposition.pass_iff]
  rfl

theorem block_leave :
    BlockLeave.Pass mode src ↔
      Accepted sys s BlockLeave.lex BlockLeave.parse mode src
        BlockLeaveComposition.Observed := by
  rw [accepted_iff, ← BlockLeaveComposition.pass_iff]
  rfl

theorem block_missing :
    BlockMissing.Pass mode src ↔
      Accepted sys s BlockMissing.lex BlockMissing.parse mode src
        (BlockMissingComposition.Observed mode) := by
  rw [accepted_iff, ← BlockMissingComposition.pass_iff]
  rfl

theorem block_redeclare :
    BlockRedeclare.Pass mode src ↔
      Accepted sys s BlockRedeclare.lex BlockRedeclare.parse mode src
        BlockRedeclareComposition.Observed := by
  rw [accepted_iff, ← BlockRedeclareComposition.pass_iff]
  rfl

theorem typed_rab_length :
    TypedRABLength.Pass mode src ↔
      Accepted sys s TypedRABLength.lexAll TypedRABLength.parse mode src
        ResizeLength.Checked := by
  rw [accepted_iff, ← ResizeLength.pass_iff]
  rfl

theorem typed_rab_probe_single :
    TypedRABProbe.Single.Pass mode src ↔
      Accepted sys s TypedRABProbe.lexAll TypedRABProbe.Single.parse mode src
        ResizeProbe.Single.Checked := by
  rw [accepted_iff, ← ResizeProbe.Single.pass_iff]
  rfl

theorem iterator_float :
    IteratorFloat.Pass mode src ↔
      Accepted sys s IteratorFloat.lexAll IteratorFloat.parse mode src
        ResizeFloat.Checked := by
  rw [accepted_iff, ← ResizeFloat.pass_iff]
  rfl

theorem typed_rab_float :
    TypedRABFloat.Pass mode src ↔
      Accepted sys s TypedRABFloat.lexAll TypedRABFloat.parse mode src
        ResizeFloat.Typed.Checked := by
  rw [accepted_iff, ← ResizeFloat.Typed.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
