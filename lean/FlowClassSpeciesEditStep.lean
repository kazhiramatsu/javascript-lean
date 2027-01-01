import FlowClassSpeciesEditCall

/-! The edit parser accepts only the shared setup and observation
    statements. Shared method calls cannot silently enter this profile. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesEdits.EditFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open SpeciesScripts.SpeciesFlow (Code ResultCode)

def common : SpeciesScripts.SpeciesFlow.Dispatch :=
  fun _ => .blocked "disabled method in editing profile"

def command : Statement → Code Unit
  | .common s => SpeciesScripts.SpeciesFlow.command common s
  | .invoke fresh name c => (call c).bind fun
      | .normal v => SpeciesScripts.SpeciesFlow.save fresh name v
      | _ => .blocked "editing method threw"
  | .throws kind c => (call c).bind fun out => .read fun t =>
      insist (SpeciesScripts.matchesError t kind out) (.done ())
  | .index id n expected => .read fun h => fetch (SpeciesScripts.objectNamed h id) fun i =>
    (SpeciesScripts.SpeciesFlow.load i (Assign.indexKey n)).bind fun
      | .normal v => insist (SpeciesScripts.compare v expected) (.done ())
      | _ => .blocked "index getter failed"

theorem command_effect (s : Statement) (valid : s.supported = true) (h) :
    effect (command s) h = (step h s).map receipt := by
  cases s with
  | common s =>
    apply SpeciesScripts.SpeciesFlow.command_effect
    cases s <;> first | exact True.intro | cases valid
  | invoke fresh name c =>
    rw [command,step]
    apply Flow.Linear.Gate.value (call_effect c h)
    intro out t
    cases out with
    | normal v => exact SpeciesScripts.SpeciesFlow.save_effect fresh name v t
    | _ => rfl
  | throws kind c =>
    rw [command,step]
    apply Flow.Linear.Gate.value (call_effect c h)
    intro out t
    rw [effect]
    dsimp only
    cases SpeciesScripts.matchesError t kind out <;> rfl
  | index id n expected =>
    rw [command,effect,step]
    apply found
    intro i
    apply Flow.Linear.Gate.value (SpeciesScripts.SpeciesFlow.load_effect i (Assign.indexKey n) h)
    intro out t
    cases out with
    | normal v =>
      apply allow
      intro _
      rfl
    | _ => rfl

theorem caught {kind c h t} :
    Runs machine (command (.throws kind c)) h () t ↔
      ∃ out, Runs machine (call c) h out t ∧ SpeciesScripts.matchesError t kind out = true := by
  rw [command,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,seen,last⟩
    rw [Runs.read_iff,Flow.Linear.runs_iff,Flow.Linear.test] at last
    cases ok : SpeciesScripts.matchesError u kind out with
    | false => rw [ok] at last; cases last
    | true =>
      rw [ok] at last
      cases last
      exact ⟨out,seen,ok⟩
  · rintro ⟨out,seen,ok⟩
    refine ⟨out,t,seen,?_⟩
    rw [Runs.read_iff,ok]
    exact .done

end JsProof.Test262.SpeciesEdits.EditFlow
