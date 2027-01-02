import FlowClassExecRow

/-! The same generator passes through every invocation. A finite
    prefix ending in any phase other than completed is rejected. -/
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

open RegExpActions.TurnFlow (walk)
variable {xs : List Row}

def finish (phase : Phase) := decide (phase = .completed)
abbrev History (p : Program) := RegExpActions.TurnFlow.Trace (turn p) finish

theorem history_iff :
    (∃ pads, History p pads phase h xs t) ↔ RegExpExecArguments.Trace p phase h xs t := by
  induction xs generalizing phase h with
  | nil =>
    constructor
    · rintro ⟨_,run⟩
      obtain ⟨done,rfl⟩ := RegExpActions.TurnFlow.empty.mp run
      cases of_decide_eq_true done
      exact .nil
    intro ran
    cases ran
    exact ⟨[],RegExpActions.TurnFlow.empty.mpr ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    unfold History
    rw [RegExpActions.TurnFlow.any_cons (consistent p)]
    constructor
    · rintro ⟨r,first,last⟩
      exact .cons (flexible_turn.mp first) (ih.mp last)
    intro ok
    cases ok with
    | cons first last => exact ⟨_,flexible_turn.mpr first,ih.mpr last⟩

theorem canonical_history :
    History p [] phase h xs t ↔ run p phase h xs = some t := by
  induction xs generalizing phase h with
  | nil =>
    rw [History,RegExpActions.TurnFlow.empty,finish,decide_eq_true_eq,run]
    by_cases yes : phase = .completed
    · rw [ite_eq_left yes]
      exact ⟨fun ⟨_,eq⟩ => congrArg some eq.symm,fun ok => ⟨yes,(Option.some.inj ok).symm⟩⟩
    rw [ite_eq_right yes]
    exact ⟨fun e => False.elim (yes e.1),fun e => nomatch e⟩
  | cons x xs ih =>
    rw [History,RegExpActions.TurnFlow.cons (consistent p),run,Option.bind_eq_bind,Assign.bind_some_iff]
    exact ⟨fun ⟨r,first,last⟩ => ⟨r,exact_turn.mp first,ih.mp last⟩,
      fun ⟨r,first,last⟩ => ⟨r,exact_turn.mpr first,ih.mpr last⟩⟩

def scriptPlan (p : Program) (pads : Schedule) : RegExpContext.ContextFlow.Plan Unit :=
  (RegExpIterator.CloneFlow.launch p.input).bind fun _ =>
    RegExpContext.ContextFlow.heapCell.embed (walk (turn p) finish pads .active p.rows)

def Trace (p : Program) (pads : Schedule) (t : World) : Prop :=
  ∃ r, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (scriptPlan p pads) RegExpIterator.initial) (Flow.VM.start (.done ()) r) ∧
    r.heap = t

theorem trace_iff {pads} : Trace p pads t ↔
    Created p.input ∧ History p pads .active p.input.create.heap p.rows t := by
  constructor
  · rintro ⟨_,ran,rfl⟩
    obtain ⟨⟨_,_⟩,_,first,last⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp ran)
    obtain ⟨built,rfl,rfl,rfl⟩ := RegExpIterator.CloneFlow.launch_iff.mp first
    obtain ⟨w,history,rfl⟩ := RegExpContext.ContextFlow.heapCell.frame.mp last
    exact ⟨built,Flow.VM.execution_iff.mpr history⟩
  rintro ⟨built,history⟩
  exact ⟨{p.input.create with heap := t},Flow.VM.execution_iff.mpr
    (.bind (RegExpIterator.CloneFlow.launch_iff.mpr ⟨built,rfl,rfl,rfl⟩)
      (RegExpContext.ContextFlow.heapCell.frame.mpr
        ⟨t,Flow.VM.execution_iff.mp history,rfl⟩)),rfl⟩

end JsProof.Test262.RegExpExecArguments.CallFlow
