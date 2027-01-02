import FlowClassRegExpCopyRows

/-! Normalize only inactive flag slots. Retain both real heaps,
    the new lastIndex and the result arrays for subsequent rows. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCopy.CopyFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text)
open RegExpModifier (Source Entered ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpContext (Literal)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (World State matchKey)
open StringScripts.StringFlow (Code OutcomeCode V)
open StringFlags (Realm Scope original)

open RegExpModifier.ModifierFlow (tested_again)

theorem replays {r cs t} (steps : Ran r cs t) (known : Native r.heap) (scope : Scope) :
    ∃ last, Trace (refresh r scope) cs (refresh t last) := by
  induction steps generalizing scope with
  | done => exact ⟨scope,Flow.VM.execution_iff.mpr .done⟩
  | @next r a h cs t c clone queries _ ih =>
    let b := rebuild scope c.request a
    have made := restored clone scope
    have seen := tested_again clone.target.flags queries
    have rowStep : Step (refresh r scope) c ⟨h,b.final.scope⟩ :=
      ⟨b,h,made,seen,rfl⟩
    obtain ⟨last,tail⟩ := ih (known.tested clone queries) b.final.scope
    exact ⟨last,Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr
      ⟨_,(row_iff (r := refresh r scope) known).mpr rowStep,Flow.VM.execution_iff.mp tail⟩)⟩

def Complete (cs : Program) := ∃ t, Trace RegExpModifier.initial cs t

theorem complete_iff {cs} : Complete cs ↔ Verified cs := by
  refine ⟨fun ⟨t,run⟩ => ⟨t,executed (finished initial_native run).2⟩,?_⟩
  rintro ⟨t,steps⟩
  obtain ⟨last,trace⟩ := replays steps initial_native RegExpModifier.initial.scope
  exact ⟨_,trace⟩

theorem check_iff {cs} : Complete cs ↔ check cs = true := by
  refine ⟨?_,fun yes => complete_iff.mpr (verified yes)⟩
  rintro ⟨_,run⟩
  rw [check,(finished initial_native run).2]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCopy.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpCopy.CopyFlow
