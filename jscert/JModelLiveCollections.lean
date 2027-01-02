import JModelFiles
import FlowKeyedEffectsFile
import FlowKeyedGroupFile
import FlowClassRegExpFoldFile
import FlowClassRegExpLineFile
import FlowClassStringOrderFile
import FlowTypedStaticCustomFile
import FlowTypedStaticAbruptFile
import FlowTypedInputFile
import FlowTypedInputCellsFile
import FlowTypedInputHooksFile
import FlowTypedInputBigFile
import FlowTypedInputWidthFile

/-!
The group and set-like traces include callback side effects. Regular
expression and string protocols carry method selection and conversion
order. Typed inputs distinguish each early stop from a stored result.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem keyed_group {use} :
    KeyedGroup.Pass use mode src ↔ (use = .strictOnly → mode = true) ∧
      Accepted sys s KeyedGroup.lexAll KeyedGroup.parse mode src
        (KeyedGroupComposition.File use) := by
  rw [accepted_iff,← KeyedGroupComposition.pass_iff]
  rfl

theorem reg_exp_fold :
    RegExpFold.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpFold.parse mode src
        RegExpFold.FoldFlow.Complete := by
  rw [← RegExpFold.FoldFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_line :
    RegExpLine.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpLine.parse mode src
        RegExpLine.EvalFlow.Complete := by
  rw [← RegExpLine.EvalFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_split_order :
    StringSplitOrder.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringSplitOrder.parse mode src
        StringSplitOrder.OrderFlow.Complete := by
  rw [← StringSplitOrder.OrderFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem keyed_effects {helpers} :
    KeyedEffects.Pass helpers mode src ↔
      Accepted sys s KeyedEffects.lexAll KeyedEffects.parse mode src
        (KeyedEffectsComposition.File helpers) := by
  rw [accepted_iff, ← KeyedEffectsComposition.pass_iff]
  rfl

theorem typed_static_custom :
    TypedStaticCustom.Pass mode src ↔
      Accepted sys s TypedStaticCustom.lexAll TypedStaticCustom.parse mode src
        TypedStaticCustomComposition.Checked := by
  rw [accepted_iff, ← TypedStaticCustomComposition.pass_iff]
  rfl

theorem typed_static_abrupt :
    TypedStaticAbrupt.Pass mode src ↔
      Accepted sys s TypedStaticAbrupt.lexAll TypedStaticAbrupt.parse mode src
        TypedStaticAbruptComposition.Checked := by
  rw [accepted_iff, ← TypedStaticAbruptComposition.pass_iff]
  rfl

theorem typed_input :
    TypedInput.Pass mode src ↔
      Accepted sys s TypedInput.lexAll TypedInput.parse mode src
        TypedInputComposition.Checked := by
  rw [accepted_iff, ← TypedInputComposition.pass_iff]
  rfl

theorem typed_input_cells :
    TypedInputCells.Pass mode src ↔
      Accepted sys s TypedInputCells.lexAll TypedInputCells.parse mode src
        TypedInputCellsComposition.Checked := by
  rw [accepted_iff, ← TypedInputCellsComposition.pass_iff]
  rfl

theorem typed_input_hooks :
    TypedInputHooks.Pass mode src ↔
      Accepted sys s TypedInputHooks.lexAll TypedInputHooks.parse mode src
        TypedInputHooksComposition.Checked := by
  rw [accepted_iff, ← TypedInputHooksComposition.pass_iff]
  rfl

theorem typed_input_big :
    TypedInputBig.Pass mode src ↔
      Accepted sys s TypedInputBig.lexAll TypedInputBig.parse mode src
        TypedInputBigComposition.Checked := by
  rw [accepted_iff, ← TypedInputBigComposition.pass_iff]
  rfl

theorem typed_input_width :
    TypedInputWidth.Pass mode src ↔
      Accepted sys s TypedInputWidth.lexAll TypedInputWidth.parse mode src
        TypedInputWidthComposition.Checked := by
  rw [accepted_iff, ← TypedInputWidthComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
