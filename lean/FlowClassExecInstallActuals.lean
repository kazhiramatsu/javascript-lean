import FlowClassExecInspect
import FlowLinearIsolate

/-! Evaluate the held result and reset only the observation state.
    Re-install a fresh method each turn on the current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpExecArguments.CallFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpExec (Phase)
open RegExpActions (Reply Handler Installed Returned Created Input)
open RegExpActions.ActionFlow (update update_iff table models installed_iff)
open RegExpActions.TurnFlow (Checks command command_iff)
open RegExpActions.AdvanceFlow (observe observe_iff)
open RegExpSteps.StepFlow (Schedule)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
open StringScripts (World State)
open StringScripts.StringFlow (V Code allocate tick tick_effect basic basic_effect fires)
variable {h t : World} {x : Row} {s : Text} {r : Reply} {v : V} {b : Slots}
  {p : Program} {phase : Phase} {pad : Padding}

def supply (p : Program) (x : Row) : Code (V × Handler Closure) :=
  (argumentPlan x.arg).bind fun v => .read fun h =>
    (Flow.Linear.isolate (start p h) (update (.callback (Closure.mk p.slots v)))).bind
      fun pair => .write pair.2.heap (.done (v,pair.1))

def Ready (p : Program) (x : Row) (h : World) (v : V) (y : Handler Closure) :=
  ∃ u, argument h x.arg = some (v,u) ∧
    Installed (start p u) (.callback (Closure.mk p.slots v)) y

theorem supply_iff {y} :
    Runs machine (supply p x) h (v,y) t ↔ Ready p x h v y ∧ t = y.realm.heap := by
  rw [supply,Runs.bind_iff]
  constructor
  · rintro ⟨val,u,built,rest⟩
    rw [Flow.Linear.runs_iff,argument_effect] at built
    rw [Runs.read_iff,Runs.bind_iff] at rest
    obtain ⟨⟨method,r⟩,_,assigned,last⟩ := rest
    obtain ⟨wrote,rfl⟩ := Flow.Linear.isolate_iff.mp assigned
    obtain ⟨installed,rfl⟩ := update_iff.mp wrote
    rw [Runs.write_iff] at last
    cases last
    exact ⟨⟨u,built,installed⟩,rfl⟩
  rintro ⟨⟨u,built,installed⟩,rfl⟩
  refine ⟨v,u,?_,.read (.bind (Flow.Linear.isolate_iff.mpr
    ⟨update_iff.mpr ⟨installed,rfl⟩,rfl⟩) (.write .done))⟩
  rw [Flow.Linear.runs_iff,argument_effect]
  exact built

end JsProof.Test262.RegExpExecArguments.CallFlow
