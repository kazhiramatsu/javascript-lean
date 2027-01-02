import FlowClassRegExpMatchSequence

/-! A single VM program family recovers both the original relation
    and the executable checker without restricting the old witness. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchIterator.MatchFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine)
open RegExpMatch (initial)
open RegExpSteps.StepFlow (Schedule)
open StringScripts (World)
variable {h t : World} {x : Row} {xs ys : List Row} {p : List Schedule}

def Complete (p : Program) := ∃ t choices, History choices initial.heap p.requests t

def Trace (p : Program) (t : World) := History [] initial.heap p.requests t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨t,proof⟩ => ⟨t,flexible_history.mp proof⟩,
    fun ⟨t,proof⟩ => ⟨t,flexible_history.mpr proof⟩⟩

theorem check_iff {p} : (∃ t, Trace p t) ↔ check p = true := by
  constructor
  · rintro ⟨t,trace⟩
    rw [check,exact_history.mp trace]
    rfl
  unfold check
  cases ok : run initial.heap p.requests with
  | none => intro bad; cases bad
  | some t => intro _;exact ⟨t,exact_history.mpr ok⟩

theorem Trace.complete {p} (ok : Trace p t) : Complete p := ⟨t,[],ok⟩

end JsProof.Test262.RegExpMatchIterator.MatchFlow
