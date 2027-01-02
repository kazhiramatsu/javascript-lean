import FlowClassRegExpStepExact

/-! Existential placement choices recover the relation with its
    original quantifiers and preserve every intermediate heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSteps.StepFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open Flow.ResultAllocation (Padding)
open RegExpExec (Phase)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpActions (Reply)
open RegExpActions.AdvanceFlow (observe observe_iff)
open Strings.RegExpIteration (Match)
variable {q : RegExpMatchAll.Result} {phase : Phase} {h t : World}
  {i : ObjectId} {r : Reply} {pad : Padding} {x : Match}

theorem flexible_iff {xs} :
    (∃ p, Sequence q phase p h xs t) ↔ Compared q phase h xs t := by
  induction xs generalizing phase h with
  | nil =>
    constructor
    · rintro ⟨p,run⟩
      obtain ⟨r,step,miss⟩ := nil_iff.mp run
      obtain ⟨ran,rfl⟩ := result step
      have seen := ran.observed
      rw [miss] at seen
      exact .stop ran seen (by rw [ran.captured,miss];rfl)
    intro done
    cases done with
    | @stop _ _ r ran seen _ =>
      obtain ⟨pad,step⟩ := advance_flexible.mpr ⟨ran,rfl⟩
      exact ⟨[pad],nil_iff.mpr ⟨r,step,seen.result⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨p,run⟩
      obtain ⟨r,i,step,hit,valid,tail⟩ := cons_iff.mp run
      have ran := (result step).1
      have seen := ran.observed
      rw [hit] at seen
      exact .more ran seen valid (ih.mp ⟨_,tail⟩)
    intro done
    cases done with
    | more ran seen valid tail =>
      obtain ⟨pad,step⟩ := advance_flexible.mpr ⟨ran,rfl⟩
      obtain ⟨p,rest⟩ := ih.mpr tail
      exact ⟨pad::p,cons_iff.mpr ⟨_,_,step,seen.result,valid,rest⟩⟩

theorem allowed {xs} (ok : compare q phase h xs = some t) :
    Compared q phase h xs t :=
  flexible_iff.mp ⟨[],exact_iff.mpr ok⟩

end JsProof.Test262.RegExpSteps.StepFlow
