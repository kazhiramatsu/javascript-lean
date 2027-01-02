import JModelAnnexAndTransfers
import JModelNumbers
import FlowTypedSortResizeFile
import FlowTypedRABViewsFile
import FlowResizeStableIteratorFile
import FlowResizeStableDirectFile
import FlowTypedRABResultFile
import FlowResizeAtFile
import FlowResizeAtDirectFile
import FlowResizeLocateFile
import FlowResizeLocateTypedFile
import FlowClassRegExpUnicodeMatchFile
import FlowClassStringIndexLoopFile
import FlowClassStringCharLoopFile
import FlowClassRegExpUnicodeExecFile
import FlowClassRegExpUnicodeRowsFile
import FlowJumpSumFile
import FlowJumpEvalFile
import FlowJumpLetFile
import FlowJumpBlockFile

/-!
Resizable views and searches retain every input chunk and its strict
mode. The indices of a search may depend on a prior resize. Each
string and regexp parser consumes its own authenticated source window,
and each control transfer is checked in the enclosing lexical context.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

open Values Test262.Compound

/-- Check raw operations used during sorting, indexing, and iterator
callbacks even when the pinned realm owns their original definitions. -/
theorem resize_product (x y : Number) :
    BinaryArithmetic.product x y = ArithmeticNumber.product x y := rfl

theorem resize_quotient (x y : Number) :
    BinaryArithmetic.quotient x y = ArithmeticNumber.quotient x y := rfl

theorem resize_remainder (x y : Number) :
    BinaryArithmetic.remainder x y = ArithmeticNumber.remainder x y := rfl

/-- Keep the entire decoded list in the postcondition. Some files
authenticate both the grouping and the trace of individual requests. -/
def linkedSource {I P : Type} (sys : Flow.System W Q R) (s : W)
    (read : String → Option I) (group : List I → Option P)
    (mode : Bool) (src : String) (observed : List I → P → Prop) : Prop :=
  ∃ pre body tree, src = script mode (pre ++ body) ∧ headerGrammar pre = true ∧
    Flow.wp sys (decodeChunks read true tree)
      (fun result t => t = s ∧ result.2 = body ∧
        ∃ p, group result.1 = some p ∧ observed result.1 p) s

theorem linked_source_iff {I P : Type} {read : String → Option I} {group : List I → Option P}
    {observed : List I → P → Prop} :
    linkedSource sys s read group mode src observed ↔
      ∃ pre body items p, src = script mode (pre ++ body) ∧ headerOK pre = true ∧
        IteratorFragments.Spells read true items body ∧ group items = some p ∧ observed items p := by
  constructor
  · rintro ⟨pre,body,tree,eq,h,⟨items,text⟩,t,ran,_,same,p,parsed,result⟩
    change text = body at same
    subst body
    exact ⟨pre,text,items,p,eq,(headerOK_eq pre).trans h,(decoded ran).1,parsed,result⟩
  · rintro ⟨pre,body,items,p,eq,h,spell,parsed,result⟩
    obtain ⟨tree,ran⟩ := decoder_complete (sys := sys) (s := s) spell
    exact ⟨pre,body,tree,eq,(headerOK_eq pre).symm.trans h,
      (items,body),s,ran,rfl,rfl,p,parsed,result⟩

theorem typed_sort_resize :
    TypedSortResize.Staged.Pass mode src ↔
      groupedSource sys s TypedSortResize.readPiece TypedSortResize.grouped mode src
        TypedSortResizeComposition.Checked := by
  rw [grouped_source_iff, ← TypedSortResizeComposition.pass_iff]
  rfl

theorem typed_rab_views :
    TypedRABViews.Staged.Pass mode src ↔
      groupedSource sys s TypedRABViews.read TypedRABViews.grouped mode src
        ResizeViews.Passed := by
  rw [grouped_source_iff, ← ResizeViews.pass_iff]
  rfl

theorem iterator_stable {helpers : Bool} :
    IteratorStable.Staged.Pass helpers mode src ↔
      groupedSource sys s IteratorStable.read IteratorStable.Staged.grouped mode src
        (ResizeStable.Passed helpers) := by
  rw [grouped_source_iff, ← ResizeStable.pass_iff]
  rfl

theorem typed_rab_stable {helpers : Bool} :
    TypedRABStable.Staged.Pass helpers mode src ↔
      groupedSource sys s TypedRABStable.read TypedRABStable.Staged.grouped mode src
        (ResizeStable.DirectFile.Passed helpers) := by
  rw [grouped_source_iff, ← ResizeStable.DirectFile.pass_iff]
  rfl

theorem typed_rab_result :
    TypedRABResult.Staged.Pass mode src ↔
      groupedSource sys s TypedRABResult.read TypedRABResult.grouped mode src
        ResizeResults.Passed := by
  rw [grouped_source_iff, ← ResizeResults.pass_iff]
  rfl

theorem iterator_at :
    IteratorAt.Staged.Pass mode src ↔
      groupedSource sys s IteratorAt.read IteratorAt.grouped mode src
        ResizeAt.Passed := by
  rw [grouped_source_iff, ← ResizeAt.pass_iff]
  rfl

theorem typed_rab_at :
    TypedRABAt.Staged.Pass mode src ↔
      groupedSource sys s TypedRABAt.read TypedRABAt.grouped mode src
        ResizeAt.Typed.Passed := by
  rw [grouped_source_iff, ← ResizeAt.Typed.pass_iff]
  rfl

theorem iterator_locate :
    IteratorLocate.Staged.Pass mode src ↔
      linkedSource sys s IteratorLocate.read IteratorLocate.grouped mode src
        ResizeLocate.Passed := by
  rw [linked_source_iff, ← ResizeLocate.pass_iff]
  rfl

theorem typed_rab_locate :
    TypedRABLocate.Staged.Pass mode src ↔
      linkedSource sys s TypedRABLocate.read TypedRABLocate.grouped mode src
        ResizeLocate.Typed.Passed := by
  rw [linked_source_iff, ← ResizeLocate.Typed.pass_iff]
  rfl

theorem regexp_unicode_match :
    RegExpUnicodeMatch.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpUnicodeMatch.parse mode src
        RegExpUnicodeMatch.MatcherFlow.Complete := by
  rw [← RegExpUnicodeMatch.MatcherFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_index_loop :
    StringIndexLoop.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringIndexLoop.parse mode src
        StringIndexLoop.WindowFlow.Complete := by
  rw [← StringIndexLoop.WindowFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_char_loop :
    StringCharLoop.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringCharLoop.parse mode src
        StringCharLoop.WindowFlow.Complete := by
  rw [← StringCharLoop.WindowFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_unicode_exec :
    RegExpUnicodeExec.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpUnicodeExec.parse mode src
        RegExpUnicodeExec.ExecFlow.Complete := by
  rw [← RegExpUnicodeExec.ExecFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_unicode_rows :
    RegExpUnicodeRows.Pass mode src ↔ ∃ ss,
      Accepted sys s (RegExpModifierParts.lex ss) RegExpUnicodeRows.parse mode src
        RegExpUnicodeRows.GroupFlow.Complete := by
  rw [← RegExpUnicodeRows.GroupFlow.pass_iff]
  exact exists_congr (fun ss => accepted_iff.symm)

theorem jump_sum :
    JumpSum.Pass mode src ↔
      Accepted sys s JumpSum.lex JumpSum.parse mode src
        JumpSumComposition.Observed := by
  rw [accepted_iff, ← JumpSumComposition.pass_iff]
  rfl

theorem jump_eval :
    JumpEval.Pass mode src ↔
      Accepted sys s JumpEval.lex JumpEval.parse mode src
        JumpEvalComposition.Observed := by
  rw [accepted_iff, ← JumpEvalComposition.pass_iff]
  rfl

theorem jump_let :
    JumpLet.Pass mode src ↔
      Accepted sys s JumpLet.lex JumpLet.parse mode src
        JumpLetComposition.Observed := by
  rw [accepted_iff, ← JumpLetComposition.pass_iff]
  rfl

theorem jump_block :
    JumpBlock.Pass mode src ↔
      Accepted sys s JumpBlock.lex JumpBlock.parse mode src
        JumpBlockComposition.Observed := by
  rw [accepted_iff, ← JumpBlockComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
