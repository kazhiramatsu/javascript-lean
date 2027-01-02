import FlowClassExecInstallActuals

/-! Keep the method setup before next and field checks after next.
    The expected observations do not determine the callback result. -/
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

open RegExpActions.TurnFlow (Consistent Turn canonical flexible)
open RegExpActions (operations)

def turn (p : Program) : Turn Row := fun pad phase x =>
  (supply p x).bind fun pair =>
    command (table pair.2 body) (operations pair.2 callback) p.input pad phase
      (verify p.input.subject p.slots x pair.1)

theorem consistent (p) : Consistent (turn p) := by
  intro pad phase x h r t run
  obtain ⟨pair,u,_,call⟩ := Runs.bind_iff.mp run
  exact ((command_iff (verifies ..)).mp call).2.2

theorem flexible_turn : (∃ pad, Runs machine (turn p pad phase x) h r r.heap) ↔
    Invoked p phase h x r := by
  constructor
  · rintro ⟨pad,run⟩
    obtain ⟨⟨v,y⟩,_,setup,call⟩ := Runs.bind_iff.mp run
    obtain ⟨⟨u,held,installed⟩,rfl⟩ := supply_iff.mp setup
    exact ⟨v,u,y,held,installed,(flexible (models implements y) fires
      (verifies ..)).mp ⟨pad,call⟩⟩
  rintro ⟨v,u,y,held,installed,called,seen⟩
  obtain ⟨pad,call⟩ := (flexible (models implements y) fires
    (verifies ..)).mpr ⟨called,seen⟩
  exact ⟨pad,.bind (supply_iff.mpr ⟨⟨u,held,installed⟩,rfl⟩) call⟩

theorem exact_turn :
    Runs machine (turn p {} phase x) h r r.heap ↔ invoke p phase h x = some r := by
  rw [turn,Runs.bind_iff]
  constructor
  · rintro ⟨⟨v,y⟩,_,setup,call⟩
    obtain ⟨⟨u,held,installed⟩,rfl⟩ := supply_iff.mp setup
    obtain ⟨called,seen⟩ := (canonical (models implements y) fires (verifies ..)).mp call
    rw [invoke,held]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [installed_iff.mpr installed]
    dsimp only [Option.bind_some]
    rw [called]
    dsimp only [Option.bind_some]
    rw [ite_eq_left ((inspection (RegExpActions.returned called)).mpr seen)]
    rfl
  intro hit
  obtain ⟨⟨v,u⟩,held,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨y,built,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨reply,called,done⟩ := Assign.bind_some_iff.mp rest
  by_cases seen : inspect p.input.subject p.slots x v reply = true
  · rw [ite_eq_left seen] at done
    cases done
    exact ⟨_,_,supply_iff.mpr ⟨⟨u,held,installed_iff.mp built⟩,rfl⟩,
      (canonical (models implements y) fires (verifies ..)).mpr
        ⟨called,inspected (RegExpActions.returned called) seen⟩⟩
  rw [ite_eq_right seen] at done
  cases done

end JsProof.Test262.RegExpExecArguments.CallFlow
