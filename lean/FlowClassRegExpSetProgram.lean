import FlowClassRegExpSetRows

/-! The reference relation only specifies the current receiver's flag.
    Any such witness can be rerun with its exact final heap, committing
    only the new flag at each step of the caller's actual table. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSetSite.SiteFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms effect_of_implements)
open Flow.Effect (Implements)
open StringScripts (World State)
open StringScripts.StringFlow (Code OutcomeCode)
open StringFlags (Realm Scope)
open RegExpModifier (canEnter proto initial)
open RegExpModifier.ModifierFlow (scopeAfter valid_string)
open RegExpModifier.CompileFlow (instantiate instantiate_effect)
open RegExpContext.ContextFlow (heapCell Plan inspectPlan inspect_effect checked_exec_iff)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpCursor.CursorFlow (methods models)
open RegExpCursor (Method)
open RegExpSteps (ops)
open Values (Text)
variable {α : Type} {m : Language α}
variable {engine : Engine α}

theorem replay (ok : Models engine m) {r cs t} (ran : Ran m r cs t) (scope : Scope) :
    ∃ last, Trace m engine {r with scope := scope} cs ⟨t.heap,last⟩ := by
  induction ran generalizing scope with
  | done => exact ⟨scope,(trace_iff ok).mpr rfl⟩
  | @next r i u h cs t c p created seen _ ih =>
    obtain ⟨last,tail⟩ := ih (scopeAfter scope i c.source.flags)
    refine ⟨last,(trace_iff ok).mpr ?_⟩
    rw [execute,reconstruct created scope]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [observed_iff.mpr seen]
    exact (trace_iff ok).mp tail

def Complete (m : Language α) (engine : Engine α) (cs : Program) :=
  ∃ t, Trace m engine initial cs t

theorem complete_iff (ok : Models engine m) {cs} : Complete m engine cs ↔ Verified m cs := by
  refine ⟨fun ⟨_,run⟩ => ⟨_,executed ((trace_iff ok).mp run)⟩,?_⟩
  rintro ⟨t,ran⟩
  obtain ⟨scope,hit⟩ := replay ok ran initial.scope
  exact ⟨⟨t.heap,scope⟩,hit⟩

theorem check_iff (ok : Models engine m) {cs} : Complete m engine cs ↔ check m cs = true := by
  refine ⟨?_,fun good => (complete_iff ok).mpr (verified good)⟩
  rintro ⟨u,ran⟩
  rw [check,(trace_iff ok).mp ran]
  rfl

end JsProof.Test262.RegExpSetSite.SiteFlow
