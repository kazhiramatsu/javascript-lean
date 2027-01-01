import JModelFiles
import FlowClassEditFile
import FlowDataViewSharedFile
import FlowDataViewBrandFile
import FlowTypedArrayBrandFile
import FlowAsyncIteratorTwinFile
import FlowAsyncIteratorNamesFile
import FlowAsyncIteratorProxyFile

/-!
Array writes may stop before the next element. Each operation retains the
same intermediate store and callback prefix as its file semantics. For
shared buffers the source keeps the single-agent assumption.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem execution_pair {T P H L : Type} {lexer : String → JsProof.Result T}
    {parser : T → Option P} {fact : P → H → L → Prop} :
    (∃ ts p events last, LexedWith lexer mode src ts ∧ parser ts = some p ∧ fact p events last) ↔
      Accepted sys s lexer parser mode src (fun p => ∃ events last, fact p events last) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,es,w,lex,parsed,ran⟩
    exact ⟨ts,p,lex,parsed,es,w,ran⟩
  · rintro ⟨ts,p,lex,parsed,es,w,ran⟩
    exact ⟨ts,p,es,w,lex,parsed,ran⟩

theorem edit_script :
    EditScripts.Pass mode src ↔
      ∃ a b, Accepted sys s (ArrayScan.lexCut a b) EditScripts.parse mode src
        (fun ss => ss ≠ [] ∧ EditScripts.EditFlow.Checked ss) := by
  rw [← EditScripts.EditFlow.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem view_shared :
    DataViewShared.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewNumericScan.lexCut a b) DataViewShared.parse mode src
        (fun p => ∃ es t, DataViewSharedComposition.File p es t) := by
  rw [← DataViewSharedComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => execution_pair

theorem view_brand :
    DataViewBrand.Pass mode src ↔
      Accepted sys s Arrow.lexAll DataViewBrand.parse mode src
        (fun p => ∃ es t, DataViewBrandComposition.File p es t) := by
  rw [← DataViewBrandComposition.pass_iff]
  exact execution_pair

theorem typed_brand :
    TypedArrayBrands.Pass mode src ↔
      ∃ a b, Accepted sys s (AccessorScan.lexCut a b) TypedArrayBrands.parse mode src
        (fun p => ∃ es t, TypedArrayBrandComposition.File p es t) := by
  rw [← TypedArrayBrandComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => execution_pair

theorem adapter_twin :
    AsyncIteratorTwin.Pass mode src ↔
      Accepted sys s AsyncIteratorTwin.lexAll AsyncIteratorTwin.parse mode src
        (fun p => ∃ t, AsyncIteratorTwinComposition.Passed p t) := by
  rw [← AsyncIteratorTwinComposition.pass_iff]
  exact execution

theorem adapter_names :
    AsyncIteratorNames.Pass mode src ↔
      Accepted sys s AsyncIteratorNames.lexAll AsyncIteratorNames.parse mode src
        (fun p => ∃ t, AsyncIteratorNamesComposition.Trace p t) := by
  rw [← AsyncIteratorNamesComposition.pass_iff]
  exact execution

theorem adapter_proxy :
    AsyncIteratorProxy.Pass mode src ↔
      Accepted sys s AsyncIteratorProxy.lexAll AsyncIteratorProxy.parse mode src
        AsyncIteratorProxyComposition.Passed := by
  rw [accepted_iff, ← AsyncIteratorProxyComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
