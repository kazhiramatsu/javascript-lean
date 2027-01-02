import JModelAnnexAndTransfers
import FlowClassicForCountFile
import FlowClassicForContinueFile
import FlowClassicForLetFile
import FlowForOfScopeFile
import FlowClassRegExpSplitSpeciesFile
import FlowClassStringFlagsFile
import FlowClassStringPoisonFile
import FlowIteratorResizeCallbackFile
import FlowTypedRABCallbackFile

/-!
Each traversal retains its original source grammar and mode restrictions.
Split callback loops share a single declaration and run on one store.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem classic_for_let :
    ClassicForLet.Pass mode src ↔
      mode = false ∧ Accepted sys s ClassicForLet.lex ClassicForLet.parse mode src
        ClassicForLetComposition.Observed := by
  rw [accepted_iff, ← ClassicForLetComposition.pass_iff]
  rfl

theorem for_of_scope {kind : ForOf.Lexical.Mode} :
    ForOf.Lexical.Pass kind mode src ↔
      ForOf.Lexical.allowed kind mode = true ∧
      Accepted sys s ForOf.lexAll (ForOf.Lexical.read kind) mode src
        ForOfScopeComposition.Observed := by
  rw [accepted_iff, ← ForOfScopeComposition.pass_iff]
  rfl

theorem iterator_resize_callback :
    IteratorResizeCallback.Staged.Pass mode src ↔ ∃ outer,
      groupedSource sys s (IteratorResizeCallback.Staged.read outer)
        IteratorResizeCallback.Staged.assemble mode src IteratorResizeCallbackComposition.Checked := by
  rw [← IteratorResizeCallbackComposition.pass_iff]
  constructor
  · rintro ⟨pre,body,h,items,p,bind,header,spell,parse,ok⟩
    exact ⟨h,grouped_source_iff.mpr ⟨pre,body,items,p,bind,header,spell,parse,ok⟩⟩
  · rintro ⟨h,ran⟩
    obtain ⟨pre,body,items,p,bind,header,spell,parse,ok⟩ := grouped_source_iff.mp ran
    exact ⟨pre,body,h,items,p,bind,header,spell,parse,ok⟩

theorem reg_exp_split_species :
    RegExpSplitSpecies.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpSplitSpecies.parse mode src
        RegExpSplitSpecies.SiteFlow.Complete := by
  rw [← RegExpSplitSpecies.SiteFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_flags :
    StringFlags.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringFlagsScan.lexCut a b) StringFlags.parse mode src
        StringFlags.FlagFlow.Complete := by
  rw [← StringFlags.FlagFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_poison :
    StringPoison.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringFlagsScan.lexCut a b) StringPoison.parse mode src
        StringPoison.PoisonFlow.Complete := by
  rw [← StringPoison.PoisonFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem classic_for_count :
    ClassicForCount.Pass mode src ↔
      Accepted sys s ClassicForCount.lex ClassicForCount.parse mode src
        ClassicForCountComposition.Observed := by
  rw [accepted_iff, ← ClassicForCountComposition.pass_iff]
  rfl

theorem classic_for_continue :
    ClassicForContinue.Pass mode src ↔
      Accepted sys s ClassicForContinue.lex ClassicForContinue.parse mode src
        ClassicForContinueComposition.Observed := by
  rw [accepted_iff, ← ClassicForContinueComposition.pass_iff]
  rfl

theorem typed_rab_callback :
    TypedRABCallback.Pass mode src ↔
      Accepted sys s TypedRABCallback.lexAll TypedRABCallback.parse mode src
        TypedRABCallbackComposition.Checked := by
  rw [accepted_iff, ← TypedRABCallbackComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
