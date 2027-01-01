import FlowModuleDynamicReact

/-!
Recover the complete job history from the original fuel-free relation.
Its length gives the exact budget for the original evaluator, including
one final check of the empty queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDynamicComposition
open ModuleDynamic (State Scheduler Frame Reaction Cause layout returned assertionFailed)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleDynamic (Drives pop react)

variable {p : ModuleDynamic.Program} {c : Cause} {s t : State} {jobs : List Job}

theorem pop_head {j : Job} {js : List Job} (h : s.engine.queue = j :: js) :
    (engine p c).pop s = pop s js := by
  change pop s s.engine.queue.tail = _
  rw [h]; rfl

theorem drives (h : Reactions.Runs (engine p c) s jobs t) : Drives p c s t := by
  induction h with
  | idle empty => exact .stop empty
  | next head one _ ih =>
    refine .step head ?_ ih
    rw [← pop_head (p := p) (c := c) head]
    exact one

theorem history (h : Drives p c s t) : ∃ js, Reactions.Runs (engine p c) s js t := by
  induction h with
  | stop empty => exact ⟨[],.idle empty⟩
  | step head one _ ih =>
    obtain ⟨_,rest⟩ := ih
    refine ⟨_,.next head ?_ rest⟩
    rw [pop_head head]
    exact one

theorem budget (h : Reactions.Runs (engine p c) s jobs t) (fuel : Nat) :
    ModuleDynamic.run p c fuel s = some t ↔ jobs.length < fuel := by
  induction h generalizing fuel with
  | @idle start empty =>
    cases fuel with
    | zero => exact ⟨fun bad => (nomatch bad),fun bad => False.elim (Nat.not_lt_zero _ bad)⟩
    | succ n =>
      change start.engine.queue = [] at empty
      rw [ModuleDynamic.run,empty]
      exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => rfl⟩
  | @next start mid last j js tail head one _ ih =>
    change start.engine.queue = j :: js at head
    rw [pop_head head] at one
    change react p c (pop start js) j = some mid at one
    cases fuel with
    | zero => exact ⟨fun bad => (nomatch bad),fun bad => False.elim (Nat.not_lt_zero _ bad)⟩
    | succ n =>
      rw [ModuleDynamic.run,head]
      dsimp only
      rw [one]
      exact (ih n).trans Nat.succ_lt_succ_iff.symm

theorem launch_iff {early : Bool} :
    effect (launch p c early) (initial {}) = some ((),s) ↔
      ModuleDynamic.start p c early = some s := by
  rw [start_eq]
  cases ModuleDynamic.start p c early with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => (nomatch bad)⟩
  | some t =>
    constructor
    · intro eq; cases eq; rfl
    · intro eq; cases eq; rfl

end JsProof.Test262.ModuleDynamicComposition
