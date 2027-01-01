import JModelFiles
import FlowClassSortFile
import FlowTypedIndexRealmFile
import FlowBufferSlotsFile

/-!
Sort schedules preserve the selected comparison policy. Cross-realm
stores and buffer observations retain their source and host requirements.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem sort_schedule {compare} :
    SortScripts.Pass compare mode src ↔
      ∃ a b, Accepted sys s (ArrayBlocks.lexCut a b) SortScripts.parse mode src
        (fun ss => ss ≠ [] ∧ SortScripts.SortFlow.Checked compare ss) := by
  rw [← SortScripts.SortFlow.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_index_realm :
    TypedArrayIndexRealm.Pass mode src ↔
      ∃ a b, Accepted sys s (TypedArrayResizeScan.lexCut a b) TypedArrayIndexRealm.parse mode src
        TypedArrayIndexRealmComposition.Verified := by
  rw [← TypedArrayIndexRealmComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem buffer_slots {host} :
    BufferSlots.Verified host mode src ↔
      Accepted sys s BufferSlots.lex BufferSlots.parse mode src (fun p =>
        ∃ r, DataViewFlow.Trace (BufferSlotsComposition.program p) () r () ∧
          (r.detachments != 0) = host) := by
  rw [accepted_iff,← BufferSlotsComposition.verified_iff]
  constructor
  · rintro ⟨ts,p,r,l,read,ran,count⟩
    exact ⟨ts,p,l,read,r,ran,count⟩
  · rintro ⟨ts,p,l,read,r,ran,count⟩
    exact ⟨ts,p,r,l,read,ran,count⟩

end JsProof.JSCert.Registered.Files
