import JModelFiles
import FlowKeyedCombineFile
import FlowKeyedRequestFile
import FlowClassStringChainFile
import FlowClassRegExpLiteralFile
import FlowClassRegExpCursorFile
import FlowTypedCtorCopyFile
import FlowTypedCtorIndexFile

/-!
Calls to set-like methods retain the record order and callback
state. An unlimited sequence and a particular test budget have distinct
proofs. The script projection uses the former.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem keyed_request {use} :
    KeyedRequest.Pass use mode src ↔ (use = .strictOnly → mode = true) ∧
      Accepted sys s KeyedRequest.lexAll KeyedRequest.parse mode src
        (fun p => ∃ state, KeyedRequestComposition.File use p state) := by
  rw [accepted_iff,← KeyedRequestComposition.pass_iff]
  rfl

theorem string_calls :
    StringCalls.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringCalls.parse mode src
        StringCalls.CallFlow.Complete := by
  rw [← StringCalls.CallFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_literal :
    RegExpLiteral.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpLiteral.parse mode src
        RegExpLiteral.LiteralFlow.Complete := by
  rw [← RegExpLiteral.LiteralFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_cursor :
    RegExpCursor.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpCursor.parse mode src
        RegExpCursor.CursorFlow.Complete := by
  rw [← RegExpCursor.CursorFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem keyed_combine {helpers} :
    KeyedCombine.Pass helpers mode src ↔
      Accepted sys s KeyedCombine.lexAll KeyedCombine.parse mode src
        (KeyedCombineComposition.File helpers) := by
  rw [accepted_iff, ← KeyedCombineComposition.pass_iff]
  rfl

theorem typed_ctor_copy :
    TypedCtorCopy.Pass mode src ↔
      Accepted sys s TypedCtorCopy.lexAll TypedCtorCopy.parse mode src
        TypedCtorCopyComposition.Checked := by
  rw [accepted_iff, ← TypedCtorCopyComposition.pass_iff]
  rfl

theorem typed_ctor_index :
    TypedCtorIndex.Pass mode src ↔
      Accepted sys s TypedCtorIndex.lexAll TypedCtorIndex.parse mode src
        TypedCtorIndexComposition.Checked := by
  rw [accepted_iff,← TypedCtorIndexComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
