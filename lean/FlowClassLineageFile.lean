import FlowClassLineageCommand

/-! Instantiation and execution are separate passes. The append rule
    for a command sequence applies only after declarations are installed.
    The execution heap is shared across all commands. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectLineage.LineageFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)

def instantiateCode := Flow.Series.compile declareOne
def commands := Flow.Series.compile instruction

theorem install_effect (cs h) :
    effect (instantiateCode cs) h = (instantiate h cs).map receipt :=
  Flow.Linear.Commands.series (run := declare) (walk := instantiate)
    declared (fun _ => rfl) (fun _ _ _ => rfl) _ _

theorem commands_effect (cs h) :
    effect (commands cs) h = (execute h cs).map receipt :=
  Flow.Linear.Commands.series (run := step) (walk := execute)
    instruction_effect (fun _ => rfl) (fun _ _ _ => rfl) _ _

theorem instantiated {cs h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (instantiateCode cs) h)
      (Flow.VM.start (.done ()) t) ↔ Prepared h cs t :=
  (Flow.Linear.Commands.trace (install_effect cs h)).trans instantiate_iff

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
  (instantiateCode p.commands).bind fun _ => commands p.commands

theorem compiled (p : Program) : effect (compile p) initial = p.run.map receipt :=
  Flow.Linear.Framed.then_heap (install_effect p.commands initial)
    (g := fun h => execute h p.commands) (commands_effect p.commands)

def Executed (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) initial)
    (Flow.VM.start (.done ()) t)

theorem executed_iff {p t} :
    Executed p t ↔ ∃ h, Prepared initial p.commands h ∧ Ran h p.commands t :=
  (Flow.Linear.Commands.trace (compiled p)).trans run_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.interesting = true ∧ Executed p t

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ObjectLineage.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,focus,done⟩
    obtain ⟨h,a,b⟩ := executed_iff.mp done
    exact ⟨ts,p,l,r,focus,h,t,a,b⟩
  · rintro ⟨ts,p,l,r,focus,h,t,a,b⟩
    exact ⟨ts,p,t,l,r,focus,executed_iff.mpr ⟨h,a,b⟩⟩

end JsProof.Test262.ObjectLineage.LineageFlow
