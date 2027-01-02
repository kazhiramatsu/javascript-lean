import FlowClassRegExpTurnPlan
import FlowClassRegExpCompare
import Test262RegExpExecArguments

/-! Each zero-formal callback allocates its own arguments object.
    Save the reference before counting the invocation and returning the held value. -/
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

def argumentPlan : Option Text → Code V
  | none => .done (.primitive .null)
  | some text => basic (.array (some (.text text)))

theorem argument_effect (arg h) : effect (argumentPlan arg) h = argument h arg := by
  cases arg with
  | none => rfl
  | some text => exact basic_effect (.array (some (.text text))) h

def remember (b : Slots) (s : Text) : Code Unit :=
  (allocate (actual s)).bind fun i => .read fun t =>
  .write {t with extra.locals := ⟨b.args,.object i,false⟩ :: t.extra.locals} (.done ())

theorem remembered (b s h) : effect (remember b s) h = some ((),capture h b s) := rfl

def body : RegExpActions.ActionFlow.Port Closure := fun c _ s =>
  (remember c.slots s).bind fun _ =>
  (tick (some c.slots.count)).bind fun _ =>
    .done (.normal c.held)

theorem implements : RegExpActions.ActionFlow.Implements body callback := by
  intro c i s h
  dsimp only [body,callback]
  rw [sequence,remembered]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,tick_effect]
  cases StringScripts.bump .. <;> rfl

theorem reflected {i c out} (ok : Runs machine (body c i s) h out t) :
    out = .normal c.held ∧ t.extra.ticks = c.slots.count :: h.extra.ticks ∧
    t.nodes = (h.allocate (actual s)).2.nodes := by
  obtain ⟨u,eq,more⟩ := called ((implements c i s h).symm.trans (Flow.Linear.runs_iff.mp ok))
  cases eq
  exact ⟨rfl,more⟩

end JsProof.Test262.RegExpExecArguments.CallFlow
