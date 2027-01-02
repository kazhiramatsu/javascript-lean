import FlowClassWordReady
import FlowClassChoiceSeries

/-! Run compareIterator in the rebuilt realm. Recheck the exact projection on the final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWordFallback.BindingFlow
open Objects
open Flow.Linear (machine isolate)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpWord (Argument Binding Builtin Reloaded Compared Projects)
open RegExpWord.BindingFlow (Routine active reload reload_iff replace replace_iff
  project project_iff subject_valid)
open RegExpWord.WordFlow (walk history_iff)
open RegExpSteps.StepFlow (Schedule)
open StringScripts (World)
variable {p : Body} {b d : Binding} {a : Argument} {h : World} {xs ys : List Argument}

def call (p : Body) (pads : Schedule) (d : Binding) : Plan Unit :=
  (reload p.subject p.global).bind fun _ =>
    heapCell.embed ((walk pads d.handler p.global p.subject (.ready 0) p.tests).bind fun _ =>
      project d)

def Returns (p : Body) (d : Binding) (h : World) :=
  ∃ pads r, Flow.Runs machine (call p pads d) d.realm () r ∧ r.heap = h

theorem return_iff (builtin : Builtin d.handler) :
    Returns p d h ↔ Reloaded d p.subject p.global ∧
      Compared d.handler p.global p.subject (.ready 0) (d.start p.global).2 p.tests h ∧ Projects d h := by
  constructor
  · rintro ⟨pads,_,run,rfl⟩
    obtain ⟨_,_,before,during⟩ := Flow.Runs.bind_iff.mp run
    obtain ⟨ok,rfl⟩ := (reload_iff builtin).mp before
    obtain ⟨t,work,rfl⟩ := heapCell.frame.mp during
    obtain ⟨_,u,loop,finish⟩ := Flow.Runs.bind_iff.mp work
    obtain ⟨view,rfl⟩ := project_iff.mp finish
    exact ⟨ok,(history_iff ok.ready (subject_valid ok).2 (Strings.WordPattern.initial _ _)).mp
      ⟨pads,Flow.VM.execution_iff.mpr loop⟩,view⟩
  rintro ⟨ok,test,view⟩
  obtain ⟨pads,loop⟩ := (history_iff ok.ready (subject_valid ok).2
    (Strings.WordPattern.initial _ _)).mpr test
  exact ⟨pads,{active d p.global with heap := h},
    .bind ((reload_iff builtin).mpr ⟨ok,rfl⟩) (heapCell.frame.mpr
      ⟨h,.bind (Flow.VM.execution_iff.mp loop) (project_iff.mpr ⟨view,rfl⟩),rfl⟩),rfl⟩

end JsProof.Test262.RegExpWordFallback.BindingFlow
