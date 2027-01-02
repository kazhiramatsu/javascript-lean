import JModelFiles
import FlowDataViewAccessFile
import FlowDataViewConversionFile
import FlowDataViewPrimitiveFile
import FlowDataViewHelpersFile
import FlowBufferMetaFile
import FlowClassStringCaseLegacyFile
import FlowClassStringLocaleLegacyFile
import FlowClassStringCaseFile
import FlowClassStringGuardFile
import FlowClassStringEntranceFile
import FlowClassStringCreationFile
import FlowTypedSetEffectsFile
import FlowTypedSetLateFile
import FlowTypedSetPayloadFile
import FlowTypedSetTablesFile

/-!
DataView and transfer observations preserve conversion schedules
and the final storage. String observations keep every source section,
the selected rendering and every invocation that can affect the result.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem data_view_access {helper} :
    DataViewAccess.Pass helper mode src ↔ ∃ a b,
      Accepted sys s (DataViewScan.lexCut a b) DataViewAccess.parse mode src
        (fun p => p.helper = helper ∧ DataViewAccessComposition.File p) := by
  rw [← DataViewAccessComposition.pass_iff]
  exact exists_congr (fun _ => exists_congr (fun _ => accepted_iff.symm))

theorem data_view_helpers {helper} :
    DataViewHelpers.Pass helper mode src ↔ ∃ a b,
      Accepted sys s (DataViewScan.lexCut a b) DataViewHelpers.parse mode src
        (fun p => p.helper = helper ∧ DataViewHelpersComposition.File p) := by
  rw [← DataViewHelpersComposition.pass_iff]
  exact exists_congr (fun _ => exists_congr (fun _ => accepted_iff.symm))

theorem data_view_conversion {helper} :
    DataViewConversion.Pass helper mode src ↔ ∃ a b,
      Accepted sys s (DataViewScan.lexCut a b) DataViewConversion.parse mode src
        (fun p => ∃ table start finish, ByteConversions.Parsed helper table ∧
          DataViewConversionComposition.File p table start finish) := by
  rw [← DataViewConversionComposition.pass_iff]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,table,start,finish,parsed,lex,read,file⟩
    exact ⟨ts,p,lex,read,table,start,finish,parsed,file⟩
  · rintro ⟨ts,p,lex,read,table,start,finish,parsed,file⟩
    exact ⟨ts,p,table,start,finish,parsed,lex,read,file⟩

theorem data_view_primitive :
    DataViewPrimitive.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) DataViewPrimitive.parse mode src
        (fun p => ∃ events world id evidence,
          DataViewPrimitiveComposition.File p events world id evidence) := by
  rw [← DataViewPrimitiveComposition.pass_iff]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,events,world,id,evidence,lex,read,file⟩
    exact ⟨ts,p,lex,read,events,world,id,evidence,file⟩
  · rintro ⟨ts,p,lex,read,events,world,id,evidence,file⟩
    exact ⟨ts,p,events,world,id,evidence,lex,read,file⟩

theorem buffer_meta {helper} :
    BufferMeta.Verified helper mode src ↔
      Accepted sys s BufferMeta.lex BufferMeta.parse mode src
        (fun p => ∃ r, BufferMetaComposition.File p r ∧ p.helper = helper) := by
  rw [← BufferMetaComposition.verified_iff]
  exact execution

theorem string_case :
    StringCase.Pass mode src ↔
      ∃ header body, src = script mode (header ++ body) ∧ headerGrammar header = true ∧
        ∃ p, StringCase.Reads body p ∧ p ≠ [] ∧ StringCase.CaseFlow.Trace p := by
  rw [← StringCase.CaseFlow.pass_iff]
  exact exists_congr fun h => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr (iff_of_eq (congrArg (· = true) (headerOK_eq h))) Iff.rfl)

theorem string_case_legacy :
    StringCaseLegacy.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringCaseLegacy.parse mode src
        StringCaseLegacy.CaseFlow.Complete := by
  rw [← StringCaseLegacy.CaseFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_locale_legacy :
    StringLocaleLegacy.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringLocaleLegacy.parse mode src
        StringLocaleLegacy.CaseFlow.Complete := by
  rw [← StringLocaleLegacy.CaseFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_guard :
    StringGuard.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringRegExpScan.lexCut a b) StringGuard.parse mode src
        StringGuard.GuardFlow.Complete := by
  rw [← StringGuard.GuardFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_entrance :
    StringEntrance.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringEntrance.parse mode src
        StringEntrance.EntranceFlow.Complete := by
  rw [← StringEntrance.EntranceFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_creation :
    StringCreation.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) StringCreation.parse mode src
        StringCreation.CreationFlow.Complete := by
  rw [← StringCreation.CreationFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem typed_set_effects :
    TypedSetEffects.Pass mode src ↔
      Accepted sys s TypedSetEffects.lexAll TypedSetEffects.parse mode src
        (TypedSetEffectsComposition.Checked false) := by
  rw [accepted_iff, ← TypedSetEffectsComposition.pass_iff]
  rfl

theorem typed_set_late :
    TypedSetLate.Pass mode src ↔
      Accepted sys s TypedSetLate.lexAll TypedSetLate.parse mode src
        (TypedSetEffectsComposition.Checked true) := by
  rw [accepted_iff, ← TypedSetLateComposition.pass_iff]
  rfl

theorem typed_set_payload :
    TypedSetPayload.Pass mode src ↔
      Accepted sys s TypedSetPayload.lexAll TypedSetPayload.parse mode src
        TypedSetPayloadComposition.Checked := by
  rw [accepted_iff, ← TypedSetPayloadComposition.pass_iff]
  rfl

theorem typed_set_tables :
    TypedSetTables.Pass mode src ↔
      Accepted sys s TypedSetTables.lexAll TypedSetTables.parse mode src
        TypedSetTablesComposition.Checked := by
  rw [accepted_iff, ← TypedSetTablesComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
