import FlowClassDataStep

/-! Reserve declarations before executing any calls. Fragments share the
    exact state, including all callback effects and allocation identities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12500
namespace JsProof.Test262.ReflectData.DataFlow
open Objects
open Objects.Reflection (Action Method)
open DescriptorScripts (State Store V)
open Descriptors.ApplyFlow (value value_effect)
open Flow.Linear (effect sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Commands (receipt)

def Executed (strict : Bool) (support : Support) (h : Store) (p : List Command) (t : Store) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (command strict support) p) h)
    (Flow.VM.start (.done ()) t)

theorem executed_iff {strict support h p t} :
    Executed strict support h p t ↔ Steps strict support h p t :=
  (Flow.Linear.Commands.series_trace (walk := run strict support)
    (command_effect strict support) (fun _ => rfl) (fun _ _ _ => rfl) p).trans run_iff

theorem append {strict support h xs ys t} :
    Executed strict support h (xs ++ ys) t ↔
      ∃ m, Executed strict support h xs m ∧ Executed strict support m ys t :=
  Flow.Series.trace_append

def compile (strict : Bool) (support : Support) (p : List Command) : Code Unit :=
  (Flow.RequestFree.embed (Descriptors.process reserve p)).bind fun _ =>
  Flow.Series.compile (command strict support) p

def File (strict : Bool) (support : Support) (p : List Command) (t : Store) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile strict support p) DescriptorScripts.fresh)
    (Flow.VM.start (.done ()) t)

theorem file_iff {strict support p t} :
    File strict support p t ↔ Executed strict support (initial p) p t := by
  rw [File,Flow.VM.execution_iff,compile,Flow.Runs.bind_iff,Executed,Flow.VM.execution_iff]
  constructor
  · rintro ⟨⟨⟩,s,declared,ran⟩
    cases (Descriptors.process_iff (sys := Descriptors.isolated)).mp
      (Flow.RequestFree.runs_iff.mp declared)
    exact ran
  · intro ran
    exact ⟨(),_,Flow.RequestFree.runs_iff.mpr
      ((Descriptors.process_iff (sys := Descriptors.isolated)).mpr rfl),ran⟩

def Pass (support : Support) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith SearchScripts.lexAll strict effective ts ∧ parse ts = some p ∧
    obligation p = true ∧ File strict support p t

theorem pass_iff {support strict effective} :
    Pass support strict effective ↔ ReflectData.Pass support strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,used,ran⟩
    exact ⟨ts,p,l,r,used,t,executed_iff.mp (file_iff.mp ran)⟩
  · rintro ⟨ts,p,l,r,used,t,ran⟩
    exact ⟨ts,p,t,l,r,used,file_iff.mpr (executed_iff.mpr ran)⟩

end JsProof.Test262.ReflectData.DataFlow
