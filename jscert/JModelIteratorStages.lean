import JModelAnnexAndTransfers
import FlowForOfAbruptFile
import FlowForOfCloseFile
import FlowForOfSuspendFile
import FlowForOfTypedFile
import FlowForOfResultFile
import FlowClassStringHookFile
import FlowClassStringMutationFile
import FlowClassStringSurfaceFile
import FlowClassStringExoticFile
import FlowClassStringAnnexSubstrFile
import FlowIteratorAttemptFile
import FlowTypedRABAttemptFile
import FlowTypedAnswerFile
import FlowTypedAnswerAnyFile
import FlowTypedAnswerBoolFile
import FlowForOfValuesFile

/-!
The five iterator clients share a machine with two distinct phases.
The observation phase consumes the exact completion of the producer.
Both staged resize clients keep the layout fixed over all fragments.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem for_of {A B : Type} (profile : ForOfComposition.Profile A B) :
    ForOf.Pass profile.old mode src ↔
      Accepted sys s ForOf.lexAll profile.old.read mode src
        (fun p => AnnexEvalComposition.Trace (profile.script p) () () ()) := by
  rw [accepted_iff, ← ForOfComposition.pass_iff]
  rfl

theorem for_of_result :
    ForOf.ResultAccess.Pass mode src ↔
      Accepted sys s ForOf.ResultAccess.lex ForOf.ResultAccess.read mode src
        (fun tasks => ∃ answers, ForOfResultComposition.Observed tasks answers) := by
  rw [accepted_iff, ← ForOfResultComposition.pass_iff]
  exact ⟨fun ⟨ts,p,answers,lex,read,ran⟩ => ⟨ts,p,lex,read,answers,ran⟩,
    fun ⟨ts,p,lex,read,answers,ran⟩ => ⟨ts,p,answers,lex,read,ran⟩⟩

theorem string_hook :
    StringHook.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringHook.parse mode src
        StringHook.HookFlow.Complete := by
  rw [← StringHook.HookFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_mutation :
    StringMutation.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) StringMutation.parse mode src
        StringMutation.MutationFlow.Complete := by
  rw [← StringMutation.MutationFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_annex_substr :
    StringAnnexSubstr.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringAnnexSubstr.parse mode src
        StringAnnexSubstr.SubstrFlow.Complete := by
  rw [← StringAnnexSubstr.SubstrFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_surface :
    StringSurface.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) (StringSurface.parseAs false) mode src
        (StringSurface.SurfaceFlow.Complete false) := by
  rw [← StringSurface.SurfaceFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_surface_helper :
    StringSurfaceHelper.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) (StringSurface.parseAs true) mode src
        (StringSurface.SurfaceFlow.Complete true) := by
  rw [← StringSurface.SurfaceFlow.helper_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem layout_iff {L I P : Type} {read : L → String → Option I}
    {assemble : List I → Option P} {observed : P → Prop} :
    (∃ pre body l items p, src = script mode (pre ++ body) ∧ headerOK pre = true ∧
      IteratorFragments.Spells (read l) true items body ∧ assemble items = some p ∧ observed p) ↔
      ∃ l, groupedSource sys s (read l) assemble mode src observed := by
  constructor
  · rintro ⟨pre,body,l,xs,p,bind,header,spell,parse,ok⟩
    exact ⟨l,grouped_source_iff.mpr ⟨pre,body,xs,p,bind,header,spell,parse,ok⟩⟩
  · rintro ⟨l,ran⟩
    obtain ⟨pre,body,xs,p,bind,header,spell,parse,ok⟩ := grouped_source_iff.mp ran
    exact ⟨pre,body,l,xs,p,bind,header,spell,parse,ok⟩

theorem iterator_attempt :
    IteratorAttempt.Staged.Pass mode src ↔ ∃ l,
      groupedSource sys s (IteratorAttempt.Staged.read l) IteratorAttempt.Staged.assemble mode src
        ResizeAttempts.ArrayChecked := by
  rw [← IteratorAttemptComposition.pass_iff]
  exact layout_iff

theorem typed_rab_attempt :
    TypedRABAttempt.Staged.Pass mode src ↔ ∃ l,
      groupedSource sys s (TypedRABAttempt.Staged.read l) TypedRABAttempt.Staged.assemble mode src
        ResizeAttempts.TypedChecked := by
  rw [← TypedRABAttemptComposition.pass_iff]
  exact layout_iff

theorem typed_answer :
    TypedAnswer.Pass mode src ↔
      Accepted sys s TypedAnswer.lexAll TypedAnswer.parse mode src
        TypedAnswerComposition.Checked := by
  rw [accepted_iff, ← TypedAnswerComposition.pass_iff]
  rfl

theorem typed_answer_any :
    TypedAnswerAny.Pass mode src ↔
      Accepted sys s TypedAnswerAny.lexAll TypedAnswerAny.parse mode src
        TypedAnswerAnyComposition.Checked := by
  rw [accepted_iff, ← TypedAnswerAnyComposition.pass_iff]
  rfl

theorem typed_answer_bool :
    TypedAnswerBool.Pass mode src ↔
      Accepted sys s TypedAnswerBool.lexAll TypedAnswerBool.parse mode src
        TypedAnswerBoolComposition.Checked := by
  rw [accepted_iff, ← TypedAnswerBoolComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
