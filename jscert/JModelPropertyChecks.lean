import JModelFiles
import FlowKeyedReceiverFile
import FlowKeyedShapeFile
import FlowClassRegExpFlagAccessFile
import FlowClassRegExpFlagDescriptorFile
import FlowClassRegExpFlagPropertyFile
import FlowClassRegExpFlagWriteFile
import FlowTypedCtorObjectFile
import FlowTypedCtorPopFile

/-!
Property checks and insertion callbacks retain the descriptor probes.
Typed iteration includes the final call that reports completion.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem regexp_flag_access :
    RegexpFlagAccess.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringFlagsScan.lexCut a b) RegexpFlagAccess.parse mode src
        RegexpFlagAccess.AccessFlow.Complete := by
  rw [← RegexpFlagAccess.AccessFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_flag_descriptor :
    RegexpFlagDescriptor.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) RegexpFlagDescriptor.parse mode src
        RegexpFlagDescriptor.DescriptorFlow.Complete := by
  rw [← RegexpFlagDescriptor.DescriptorFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_flag_property :
    RegexpFlagProperty.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) RegexpFlagProperty.parse mode src
        RegexpFlagProperty.FlagFlow.Complete := by
  rw [← RegexpFlagProperty.FlagFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_flag_write :
    RegexpFlagWrite.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegexpTermScan.lexCut a b) RegexpFlagWrite.parse mode src
        RegexpFlagWrite.WriteFlow.Complete := by
  rw [← RegexpFlagWrite.WriteFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem keyed_insert {use} :
    KeyedInsert.Pass use mode src ↔
      Accepted sys s KeyedInsert.lexAll KeyedInsert.parse mode src
        (KeyedInsertComposition.File use) := by
  rw [accepted_iff, ← KeyedInsertComposition.pass_iff]
  rfl

theorem keyed_shape {use} :
    KeyedShape.Pass use mode src ↔
      Accepted sys s KeyedShape.lexAll KeyedShape.parse mode src
        (KeyedShapeComposition.File use) := by
  rw [accepted_iff, ← KeyedShapeComposition.pass_iff]
  rfl

theorem typed_ctor_object :
    TypedCtorObject.Pass mode src ↔
      Accepted sys s TypedCtorObject.lexAll TypedCtorObject.parse mode src
        TypedCtorObjectComposition.Checked := by
  rw [accepted_iff, ← TypedCtorObjectComposition.pass_iff]
  rfl

theorem typed_ctor_pop :
    TypedCtorPop.Pass mode src ↔
      Accepted sys s TypedCtorPop.lexAll TypedCtorPop.parse mode src
        TypedCtorPopComposition.Checked := by
  rw [accepted_iff, ← TypedCtorPopComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
