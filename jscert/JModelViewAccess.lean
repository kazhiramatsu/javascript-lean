import JModelRequests
import JModelContexts
import FlowClassSearchEffectsFile
import FlowDataViewRangeFile
import FlowDataViewDetachFile
import FlowDataViewBytesFile
import FlowAsyncIteratorThisFile

/-!
Source projections for effectful searches, bounded views, detachments,
and async mapper receivers. The source cuts must concatenate to the
effective script and keep the observations and final store together.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem iterator_this :
    AsyncIteratorThis.Pass mode src ↔
      ∃ header body items cs, src = script mode (header ++ body) ∧ headerOK header = true ∧
        (∃ tree, Flow.Runs sys (decodeChunks AsyncIteratorThis.read true tree) s (items,body) s) ∧
        Flow.Runs sys (resolveInput (AsyncIteratorThis.assemble items)) s cs s ∧
        AsyncIteratorThisComposition.Sequence mode cs := by
  rw [← AsyncIteratorThisComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr fragments_iff.symm (and_congr resolve_iff.symm Iff.rfl)))

theorem view_range :
    DataViewRange.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewScan.lexCut a b) DataViewRange.parse mode src
        (fun p => ∃ events last, DataViewRangeComposition.File false p events last) := by
  rw [← DataViewRangeComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,es,w,lex,parsed,ran⟩
    exact ⟨ts,p,lex,parsed,es,w,ran⟩
  · rintro ⟨ts,p,lex,parsed,es,w,ran⟩
    exact ⟨ts,p,es,w,lex,parsed,ran⟩

theorem view_detach :
    DataViewDetach.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewScan.lexCut a b) DataViewRange.parse mode src
        (fun p => ∃ events last, DataViewRangeComposition.File true p events last) := by
  rw [← DataViewDetachComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,es,w,lex,parsed,ran⟩
    exact ⟨ts,p,lex,parsed,es,w,ran⟩
  · rintro ⟨ts,p,lex,parsed,es,w,ran⟩
    exact ⟨ts,p,es,w,lex,parsed,ran⟩

theorem view_bytes :
    DataViewBytes.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewNumericScan.lexCut a b) DataViewBytes.parse mode src
        (fun p => ∃ events last, DataViewBytesComposition.File p events last) := by
  rw [← DataViewBytesComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,es,w,lex,parsed,ran⟩
    exact ⟨ts,p,lex,parsed,es,w,ran⟩
  · rintro ⟨ts,p,lex,parsed,es,w,ran⟩
    exact ⟨ts,p,es,w,lex,parsed,ran⟩

theorem search_hooks :
    SearchEffects.Pass mode src ↔
      Accepted sys s SearchEffects.lexAll SearchEffects.parse mode src
        (fun ss => ss ≠ [] ∧ SearchEffects.HookFlow.Checked ss) := by
  rw [accepted_iff, ← SearchEffects.HookFlow.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
