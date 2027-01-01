import JModelFiles
import FlowKeyedRecordFile
import FlowTypedCtorNewFile
import FlowTypedCtorProtoFile
import FlowClassStringSearchFile
import FlowClassStringSearchUnitsFile
import FlowClassStringPositionFile
import FlowClassStringSplitFile
import FlowClassStringFormFile

/-!
Observe actual string calls, scoped constructor arguments, getter
failures and record fields. Use the precise length relation even for
exact arguments outside the conservative fast check.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem typed_ctor_realm :
    TypedCtorRealm.Pass mode src ↔
      Accepted sys s TypedCtorProto.lexAll TypedCtorProto.parse mode src
        (TypedCtorProtoComposition.Checked true) := by
  rw [accepted_iff,← TypedCtorProtoComposition.realm_iff]
  rfl

theorem string_search :
    StringSearch.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringSearch.parse mode src
        (StringSearch.SearchFlow.Complete .precise) := by
  rw [← StringSearch.SearchFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_search_units :
    StringSearchUnits.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringSearchUnits.parse mode src
        (StringSearch.SearchFlow.Complete .precise) := by
  rw [← StringSearch.SearchFlow.units_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_position :
    StringPosition.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringPosition.parse mode src
        (StringScripts.StringFlow.Complete StringScripts.StringFlow.plain StringPosition.library) := by
  rw [← StringScripts.StringFlow.position_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_form :
    StringForm.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringForm.parse mode src
        (StringScripts.StringFlow.Complete StringScripts.StringFlow.plain StringForm.library) := by
  rw [← StringScripts.StringFlow.form_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_split :
    StringSplit.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringSplitScan.lexCut a b) StringSplit.parse mode src
        StringSplit.SplitFlow.Complete := by
  rw [← StringSplit.SplitFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem typed_ctor_proto :
    TypedCtorProto.Pass mode src ↔
      Accepted sys s TypedCtorProto.lexAll TypedCtorProto.parse mode src
        (TypedCtorProtoComposition.Checked false) := by
  rw [accepted_iff, ← TypedCtorProtoComposition.pass_iff]
  rfl

theorem typed_ctor_new :
    TypedCtorNew.Pass mode src ↔
      Accepted sys s TypedCtorNew.lexAll TypedCtorNew.parse mode src
        TypedCtorNewComposition.Verified := by
  rw [accepted_iff, ← TypedCtorNewComposition.pass_iff]
  rfl

theorem keyed_record :
    KeyedRecord.Pass mode src ↔
      Accepted sys s KeyedRecord.lexAll KeyedRecord.parse mode src
        (fun p => ∃ t, KeyedRecordComposition.File p t) := by
  rw [← KeyedRecordComposition.pass_iff]
  exact execution

end JsProof.JSCert.Registered.Files
