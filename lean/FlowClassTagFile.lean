import FlowClassTagPhase

/-! Retain the model's invalid marker as a per-command check.
    A real exception may be caught. An unsupported callback may not
    masquerade as a supported exception. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag.TagFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def instruction (c : Command) : Code Unit :=
  (action c).bind fun _ =>
  .read fun t =>
  insist (decide (t.extra.invalid = false)) (.done ())

theorem instruction_effect (c h) :
    effect (instruction c) h = (step h c).map receipt := by
  rw [instruction,step]
  apply Flow.Linear.Framed.then_heap (action_effect c h)
  intro t
  rw [effect]
  apply allow
  exact fun _ => rfl

theorem stepped {c h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (instruction c) h)
      (Flow.VM.start (.done ()) t) ↔ Step h c t :=
  (Flow.Linear.Commands.trace (instruction_effect c h)).trans step_iff

theorem accepted {c h t}
    (ok : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (instruction c) h)
      (Flow.VM.start (.done ()) t)) :
    Phase h c t ∧ t.extra.invalid = false := stepped.mp ok

def prepareCode := Flow.Series.compile declareOne
def commands := Flow.Series.compile instruction

theorem prepareCode_effect (cs h) :
    effect (prepareCode cs) h = (process prepare h cs).map receipt :=
  Flow.Linear.Commands.series (run := prepare) (walk := process prepare)
    declared (fun _ => rfl) (fun _ _ _ => rfl) _ _

theorem commands_effect (cs h) :
    effect (commands cs) h = (process step h cs).map receipt :=
  Flow.Linear.Commands.series (run := step) (walk := process step)
    instruction_effect (fun _ => rfl) (fun _ _ _ => rfl) _ _

theorem instantiated {cs h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (prepareCode cs) h)
      (Flow.VM.start (.done ()) t) ↔ Prepared h cs t :=
  (Flow.Linear.Commands.trace (prepareCode_effect cs h)).trans prepare_iff

theorem ran {cs h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (commands cs) h)
      (Flow.VM.start (.done ()) t) ↔ Ran h cs t :=
  (Flow.Linear.Commands.trace (commands_effect cs h)).trans execute_iff

theorem append {cs ds h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (commands (cs ++ ds)) h)
      (Flow.VM.start (.done ()) t) ↔ ∃ u, Ran h cs u ∧ Ran u ds t := by
  rw [commands,Flow.Series.trace_append]
  constructor
  · rintro ⟨u,a,b⟩; exact ⟨u,ran.mp a,ran.mp b⟩
  · rintro ⟨u,a,b⟩; exact ⟨u,ran.mpr a,ran.mpr b⟩

def compile (p : Program) : Code Unit :=
  (prepareCode p.commands).bind fun _ => commands p.commands

theorem compiled (p : Program) : effect (compile p) initial = p.run.map receipt :=
  Flow.Linear.Framed.then_heap (prepareCode_effect p.commands initial)
    (g := fun h => process step h p.commands) (commands_effect p.commands)

def Executed (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) initial)
    (Flow.VM.start (.done ()) t)

theorem executed_iff {p t} :
    Executed p t ↔ ∃ h, Prepared initial p.commands h ∧ Ran h p.commands t :=
  (Flow.Linear.Commands.trace (compiled p)).trans run_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.commands.any Command.observes = true ∧ Executed p t

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ObjectTag.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,focus,done⟩
    obtain ⟨h,a,b⟩ := executed_iff.mp done
    exact ⟨ts,p,l,r,focus,h,t,a,b⟩
  · rintro ⟨ts,p,l,r,focus,h,t,a,b⟩
    exact ⟨ts,p,t,l,r,focus,executed_iff.mpr ⟨h,a,b⟩⟩

end JsProof.Test262.ObjectTag.TagFlow
