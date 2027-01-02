import JModelFiles
import FlowWithScopeFile
import FlowWithScopeTailFile
import FlowLexicalCaptureFile
import FlowLexicalDynamicFile
import FlowLexicalForFile
import FlowClassRegExpSplitDynamicFile
import FlowArrayHasFile
import FlowTypedOwnDetachFile
import FlowTypedOwnInfinityFile

/-!
Object environments use sloppy Scripts. Ordinary execution finishes
on an empty stack. After a structural edit, the tail proof retains a
precise paused machine and checks the surviving orders separately.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem with_scope :
    WithScope.Pass mode src ↔
      mode = false ∧
      Accepted sys s WithScope.lexAll WithScope.parse mode src WithScopeComposition.Checked := by
  rw [accepted_iff, ← WithScopeComposition.pass_iff]
  rfl

theorem with_scope_tail :
    WithScopeTail.Pass mode src ↔
      mode = false ∧
      Accepted sys s WithScope.lexAll WithScope.parse mode src WithScopeTailComposition.Checked := by
  rw [accepted_iff, ← WithScopeTailComposition.pass_iff]
  rfl

theorem lexical_dynamic {selection : LexicalDynamic.Mode} :
    LexicalDynamic.Pass selection mode src ↔
      LexicalDynamic.allowed selection mode = true ∧
      Accepted sys s AsyncFromSync.lexAll (LexicalDynamic.read selection) mode src
        (LexicalDynamicComposition.Accepted mode) := by
  rw [accepted_iff, ← LexicalDynamicComposition.pass_iff]
  rfl

theorem typed_own_infinity :
    TypedOwnInfinity.Pass src ↔
      Accepted sys s TypedOwnInfinity.lexAll TypedOwnInfinity.parse false src
        TypedOwnInfinityComposition.Checked := by
  rw [accepted_iff, ← TypedOwnInfinityComposition.pass_iff]
  rfl

theorem reg_exp_split_dynamic :
    RegExpSplitDynamic.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpSplitDynamic.parse mode src
        RegExpSplitDynamic.SplitFlow.Complete := by
  rw [← RegExpSplitDynamic.SplitFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem lexical_capture :
    LexicalCapture.Pass mode src ↔
      Accepted sys s LexicalCapture.lex LexicalCapture.parse mode src
        LexicalCaptureComposition.Observed := by
  rw [accepted_iff, ← LexicalCaptureComposition.pass_iff]
  rfl

theorem lexical_for :
    LexicalFor.Pass mode src ↔
      Accepted sys s LexicalFor.lex LexicalFor.parse mode src
        LexicalForComposition.Observed := by
  rw [accepted_iff, ← LexicalForComposition.pass_iff]
  rfl

theorem array_has {helper} :
    ArrayHas.Pass helper mode src ↔
      Accepted sys s ArrayHas.lexAll ArrayHas.parse mode src
        (ArrayHasComposition.Checked helper) := by
  rw [accepted_iff, ← ArrayHasComposition.pass_iff]
  rfl

theorem typed_own_detach :
    TypedOwnDetach.Pass mode src ↔
      Accepted sys s TypedOwnDetach.lexAll TypedOwnDetach.parse mode src
        TypedOwnDetachComposition.Checked := by
  rw [accepted_iff, ← TypedOwnDetachComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
