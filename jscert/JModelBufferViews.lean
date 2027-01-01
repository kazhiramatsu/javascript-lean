import JModelFiles
import FlowTypedArrayConstructorFile
import FlowTypedArrayConcreteFile
import FlowBufferViewFile
import FlowBufferBoundaryFile
import FlowClassRegExpContextFile
import FlowClassRegExpModeErrorFile
import FlowClassRegExpInvalidFile

/-!
The helper, strictness and regular expression lexing boundaries stay
bound to each file. Construction retains the argument cursor even on
an abrupt exit.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem typed_array_constructor :
    TypedArrayConstructors.Pass mode src ↔
      Accepted sys s Arrow.lexAll TypedArrayConstructors.parse mode src
        (fun p => ∃ e stop, TypedArrayConstructorComposition.Checked p e ∧
          (∀ call, TypedArrayConstructorComposition.New call p e p.initial.next .typeError stop) ∧
          stop = (TypedArrayConstructors.evaluate p.initial.next p.args).2 ∧ p.initial.next ≤ stop) := by
  rw [← TypedArrayConstructorComposition.pass_iff,accepted_iff]
  constructor
  · rintro ⟨ts,p,e,stop,lex,parse,done⟩
    exact ⟨ts,p,lex,parse,e,stop,done⟩
  · rintro ⟨ts,p,lex,parse,e,stop,done⟩
    exact ⟨ts,p,e,stop,lex,parse,done⟩

theorem typed_array_concrete {helper} :
    TypedArrayConcrete.PassWith helper mode src ↔ ∃ a b,
      Accepted sys s (AccessorScan.lexCut a b) TypedArrayConcrete.parse mode src
        (fun p => TypedArrayConcrete.requires p = helper ∧ TypedArrayConcreteComposition.Ran p) := by
  rw [← TypedArrayConcreteComposition.pass_with_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem buffer_view {typed} :
    BufferView.Verified typed mode src ↔
      Accepted sys s BufferView.lex BufferView.parse mode src
        (fun p => BufferViewComposition.File p ∧ p.typed = typed) := by
  rw [accepted_iff,← BufferViewComposition.verified_iff]
  rfl

theorem buffer_boundary {unresolved} :
    BufferBoundary.Verified unresolved mode src ↔
      Accepted sys s BufferBoundary.lex BufferBoundary.parse mode src
        (fun p => BufferBoundaryComposition.File mode p ∧ p.unresolved = unresolved) := by
  rw [accepted_iff,← BufferBoundaryComposition.verified_iff]
  rfl

theorem reg_exp_context :
    RegExpContext.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpContext.parse mode src
        RegExpContext.ContextFlow.Complete := by
  rw [← RegExpContext.ContextFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_mode_error :
    RegExpModeError.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpModeError.parse mode src
        RegExpModeError.ModeFlow.Complete := by
  rw [← RegExpModeError.ModeFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_invalid :
    RegExpInvalid.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpInvalid.parse mode src
        RegExpInvalid.InvalidFlow.Complete := by
  rw [← RegExpInvalid.InvalidFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

end JsProof.JSCert.Registered.Files
