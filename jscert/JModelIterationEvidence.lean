import JModelFiles
import FlowClassicForFile
import FlowLexicalUpdateFile
import FlowClassicForLabelFile
import FlowClassicForTrapFile
import FlowClassicForDeepFile
import FlowClassicForUpdateFile
import FlowClassRegExpItemsFile
import FlowClassRegExpCharacterFile
import FlowClassRegExpDelimiterFile
import FlowTypedDefineFile
import FlowTypedDefineResizeFile

/-!
The loop profiles retain their stopping conditions, control labels
and observations. The delimiter proof also tracks source reconstruction.
Typed view definitions preserve the selected descriptor area.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem classic_for_deep {kind : ClassicForDeep.Mode} :
    ClassicForDeep.Pass kind mode src ↔
      Accepted sys s ClassicForLabel.lex (ClassicForDeep.read kind) mode src
        (fun p => ClassicForDeepComposition.BoundNames p.layout mode ∧
          ClassicForDeepComposition.Printed p) := by
  rw [accepted_iff, ← ClassicForDeepComposition.pass_iff]
  rfl

theorem reg_exp_items :
    RegExpItems.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpItems.parse mode src
        RegExpItems.ItemFlow.Complete := by
  rw [← RegExpItems.ItemFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_character_classes :
    RegExpCharacterClasses.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpCharacterClasses.parse mode src
        RegExpCharacterClasses.EscapeFlow.Complete := by
  rw [← RegExpCharacterClasses.EscapeFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_delimiter :
    RegExpDelimiter.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpDelimiterScan.lexCut a b) RegExpDelimiter.parse mode src
        (fun p => (∃ spelling, RegExpDelimiter.Decoded spelling p.source) ∧
          RegExpContext.ContextFlow.Complete p) := by
  rw [← RegExpDelimiter.DelimiterFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem classic_for :
    ClassicFor.Pass mode src ↔
      Accepted sys s AsyncFromSync.lexAll ClassicFor.parse mode src
        ClassicForComposition.Observed := by
  rw [accepted_iff, ← ClassicForComposition.pass_iff]
  rfl

theorem lexical_update :
    LexicalUpdate.Pass mode src ↔
      Accepted sys s LexicalUpdate.lex LexicalUpdate.parse mode src
        LexicalUpdateComposition.Observed := by
  rw [accepted_iff, ← LexicalUpdateComposition.pass_iff]
  rfl

theorem classic_for_label :
    ClassicForLabel.Pass mode src ↔
      Accepted sys s ClassicForLabel.lex ClassicForLabel.parse mode src
        (fun p => ClassicForLabelComposition.Observed p ∧
          ∀ j ∈ p.first :: p.rest, ClassicForLabelComposition.NestedSound j) := by
  rw [accepted_iff, ← ClassicForLabelComposition.pass_iff]
  rfl

theorem classic_for_trap :
    ClassicForTrap.Pass mode src ↔
      Accepted sys s ClassicForLabel.lex ClassicForTrap.parse mode src
        ClassicForTrapComposition.ResultAt := by
  rw [accepted_iff, ← ClassicForTrapComposition.pass_iff]
  rfl

theorem classic_for_update :
    ClassicForUpdate.Pass mode src ↔
      Accepted sys s ClassicForUpdate.lex ClassicForUpdate.parse mode src
        (fun p => ClassicForUpdateComposition.Ready p.start mode ∧
          ClassicForUpdateComposition.Observed p) := by
  rw [accepted_iff, ← ClassicForUpdateComposition.pass_iff]
  rfl

theorem typed_define {area} :
    TypedDefine.Pass area mode src ↔
      Accepted sys s TypedDefine.lexAll (TypedDefine.parse area) mode src
        (TypedDefineComposition.Checked area) := by
  rw [accepted_iff, ← TypedDefineComposition.pass_iff]
  rfl

theorem typed_define_resize :
    TypedDefineResize.Pass mode src ↔
      Accepted sys s TypedDefineResize.lexAll TypedDefineResize.parse mode src
        TypedDefineResizeComposition.Checked := by
  rw [accepted_iff, ← TypedDefineResizeComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
