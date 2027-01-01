import FlowModuleThenReact

/-! Project the actual FIFO job list in both directions, including
    enough fuel to test for termination after the final handler. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleThenComposition
open ModuleThen (State World View Request Reaction Engine Action)
open ModuleDynamic (returned assertionFailed)
open Async (Outcome)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleThen (Drives)

variable {r : Request} {s t : State} {jobs : List Job}

theorem reaction {j : Job} {js : List Job} (h : s.engine.queue = j :: js) :
    (engine r).handle ((engine r).pop s) j = ModuleThen.react r s j js := by
  change react r (pop s s.engine.queue.tail) j = _
  rw [h]
  exact react_pop ..

theorem drives (h : Reactions.Runs (engine r) s jobs t) : Drives r s t := by
  induction h with
  | idle empty => exact .stop empty
  | next head one _ ih =>
    rw [reaction head] at one
    exact .step head one ih

theorem history (h : Drives r s t) : ∃ js, Reactions.Runs (engine r) s js t := by
  induction h with
  | stop empty => exact ⟨[],.idle empty⟩
  | step head one _ ih =>
    obtain ⟨_,rest⟩ := ih
    refine ⟨_,.next head ?_ rest⟩
    rw [reaction head]
    exact one

theorem budget (h : Reactions.Runs (engine r) s jobs t) (fuel : Nat) :
    ModuleThen.run r fuel s = some t ↔ jobs.length < fuel := by
  induction h generalizing fuel with
  | @idle start empty =>
    cases fuel with
    | zero => exact ⟨fun bad => (nomatch bad),fun bad => False.elim (Nat.not_lt_zero _ bad)⟩
    | succ n =>
      change start.engine.queue = [] at empty
      rw [ModuleThen.run,empty]
      exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => rfl⟩
  | @next start mid last j js tail head one _ ih =>
    change start.engine.queue = j :: js at head
    rw [reaction head] at one
    cases fuel with
    | zero => exact ⟨fun bad => (nomatch bad),fun bad => False.elim (Nat.not_lt_zero _ bad)⟩
    | succ n =>
      rw [ModuleThen.run,head]
      dsimp only
      rw [one]
      exact (ih n).trans Nat.succ_lt_succ_iff.symm

theorem launch_iff {w : World} :
    effect (launch r) (initial w) = some ((),s) ↔ ModuleThen.initial r w = some s := by
  rw [start_eq]
  cases ModuleThen.initial r w with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => (nomatch bad)⟩
  | some t => constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.Test262.ModuleThenComposition
