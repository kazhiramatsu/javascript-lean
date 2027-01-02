import JModelCallersAndSlices
import FlowVariableHoistFile
import FlowVariableGlobalFile
import FlowVariableFrameFile
import FlowGlobalConstructorFile
import FlowClassStringGlobalFile
import FlowClassStringTrimTypesFile
import FlowClassStringTrimBoxFile
import FlowClassStringTrimJoinFile
import FlowClassStringTrimCallableFile
import FlowClassStringAtFile
import FlowTypedNaNCopyFile
import FlowTypedNaNOriginFile
import FlowTypedNaNCompareFile

/-!
Relate global bindings, primitive conversion and NaN observations to source execution.
The source modes for eval and strict scripts constrain the reader before execution.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem variable_hoist {m : VariableHoist.Mode} :
    VariableHoist.Pass m mode src ↔ VariableHoist.allowed m mode = true ∧
      Accepted sys s AsyncFromSync.lexAll (VariableHoist.read m) mode src
        VariableHoistComposition.Observed := by
  rw [accepted_iff, ← VariableHoistComposition.pass_iff]
  rfl

theorem variable_global {m : VariableGlobal.Mode} :
    VariableGlobal.Pass m mode src ↔ VariableGlobal.allowed m mode = true ∧
      Accepted sys s VariableGlobal.lex (VariableGlobal.read m) mode src
        VariableGlobalComposition.Observed := by
  rw [accepted_iff, ← VariableGlobalComposition.pass_iff]
  rfl

theorem string_global :
    StringGlobal.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) StringGlobal.parse mode src
        StringGlobal.GlobalFlow.Complete := by
  rw [← StringGlobal.GlobalFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_trim_types :
    StringTrimTypes.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) StringTrimTypes.parse mode src
        StringTrimTypes.TypesFlow.Complete := by
  rw [← StringTrimTypes.TypesFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_trim_box :
    StringTrimBox.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) StringTrimBox.parse mode src
        StringTrimBox.BoxFlow.Complete := by
  rw [← StringTrimBox.BoxFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_trim_join :
    StringTrimJoin.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) StringTrimJoin.parse mode src
        StringTrimJoin.SumFlow.Complete := by
  rw [← StringTrimJoin.SumFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_trim_callable :
    StringTrimCallable.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) StringTrimCallable.parse mode src
        StringTrimCallable.CallableFlow.Complete := by
  rw [← StringTrimCallable.CallableFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_at_primitive :
    StringAtPrimitive.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringAtPrimitive.parse mode src
        StringAtPrimitive.AtFlow.Complete := by
  rw [← StringAtPrimitive.AtFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem variable_frame :
    VariableFrame.Pass mode src ↔
      Accepted sys s VariableFrame.lex VariableFrame.parse mode src
        VariableFrameComposition.Observed := by
  rw [accepted_iff, ← VariableFrameComposition.pass_iff]
  rfl

theorem global_constructor {helper : Bool} :
    GlobalConstructor.Pass helper mode src ↔
      Accepted sys s GlobalConstructor.lexAll GlobalConstructor.parse mode src
        (GlobalConstructorComposition.Verified helper) := by
  rw [accepted_iff, ← GlobalConstructorComposition.pass_iff]
  rfl

theorem typed_nan_copy :
    TypedNaNCopy.Pass mode src ↔
      Accepted sys s TypedNaNCopy.lexAll TypedNaNCopy.parse mode src
        NaNFlow.Copy.Checked := by
  rw [accepted_iff, ← NaNFlow.Copy.pass_iff]
  rfl

theorem typed_nan_origin :
    TypedNaNOrigin.Pass mode src ↔
      Accepted sys s TypedNaNOrigin.lexAll TypedNaNOrigin.parse mode src
        NaNFlow.Origin.Checked := by
  rw [accepted_iff, ← NaNFlow.Origin.pass_iff]
  rfl

theorem typed_nan_compare :
    TypedNaNCompare.Pass mode src ↔
      Accepted sys s TypedNaNCompare.lexAll TypedNaNCompare.parse mode src
        NaNFlow.Comparison.Checked := by
  rw [accepted_iff, ← NaNFlow.Comparison.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
