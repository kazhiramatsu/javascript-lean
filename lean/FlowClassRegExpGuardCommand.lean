import FlowClassRegExpGuardCheck

/-! Allocate a new regexp, run its exec method, then bind its result
    identity to the full list of assertions. Only the first two stages
    may change the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpGuard.GuardFlow
open Objects
open Values (Text Number)
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open RegExpCore (AnswerId)
open RegExpMatch.AccessFlow (load load_effect)
open StringFlags (Realm Scope)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpContext.ContextFlow (heapCell Plan)

def verify (p : RegExpContext.Literal) (i : ObjectId) (x : Row) : Code Unit :=
  (RegExpContext.ContextFlow.run p.rule i .exec (.text x.input)).bind fun
    | .normal answer => Flow.Series.compile (observe answer) x.probes
    | _ => .blocked "expected a normal exec call"

theorem verify_iff {p i x h t} :
    Runs machine (verify p i x) h () t ↔
      ∃ a, RegExpContext.Invoked p.rule i .exec (.text x.input) h (.normal a,t) ∧
        Checks t a x.probes := by
  rw [verify,Runs.bind_iff]
  constructor
  · rintro ⟨result,u,first,tail⟩
    cases result with
    | normal a =>
      obtain ⟨checks,rfl⟩ := probes_iff.mp tail
      exact ⟨a,RegExpContext.ContextFlow.run_iff.mp first,checks⟩
    | _ => cases tail
  rintro ⟨a,seen,checks⟩
  exact ⟨.normal a,t,RegExpContext.ContextFlow.run_iff.mpr seen,probes_iff.mpr ⟨checks,rfl⟩⟩

def command (x : Row) : Plan Unit :=
  (createPlan x.source).bind fun a => heapCell.embed (verify a.1 a.2 x)

theorem step_iff {r x t} :
    Runs machine (command x) r () t ↔
      ∃ p i u a h, RegExpModifier.createRx r x.source = some (p,i,u) ∧
        RegExpContext.Invoked p.rule i .exec (.text x.input) u.heap (.normal a,h) ∧
        Checks h a x.probes ∧ {u with heap := h} = t := by
  rw [command,Runs.bind_iff]
  constructor
  · rintro ⟨⟨p,i⟩,u,start,more⟩
    obtain ⟨h,step,eq⟩ := heapCell.frame.mp more
    obtain ⟨a,ran,checks⟩ := verify_iff.mp step
    exact ⟨p,i,u,a,h,create_iff.mp start,ran,checks,eq⟩
  rintro ⟨p,i,u,a,h,created,ran,checks,rfl⟩
  exact ⟨(p,i),u,create_iff.mpr created,heapCell.frame.mpr
    ⟨h,verify_iff.mpr ⟨a,ran,checks⟩,rfl⟩⟩

theorem completed {r x t} (ok : Runs machine (command x) r () t) :
    ∃ a, Called r x.source x.input a t ∧ Checks t.heap a x.probes := by
  obtain ⟨p,i,u,a,h,made,seen,checks,rfl⟩ := step_iff.mp ok
  exact ⟨a,⟨p,i,u,RegExpModifier.entered made,seen,rfl⟩,checks⟩

end JsProof.Test262.RegExpGuard.GuardFlow
