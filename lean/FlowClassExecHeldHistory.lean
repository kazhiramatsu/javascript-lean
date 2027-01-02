import FlowClassExecHeldTurn

/-! Unlike the argument script, this probe does not require that the
    last request is terminal. The generator can be suspended at the end. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpExecReuse.ReuseFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpExec (Phase lastKey)
open RegExpActions (Reply Handler Installed Returned Created Input)
open RegExpActions.ActionFlow (update update_iff installed_iff)
open RegExpActions.TurnFlow (Checks command command_iff)
open RegExpActions.AdvanceFlow (observe observe_iff)
open RegExpSteps.StepFlow (Schedule)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
open RegExpContext.ContextFlow (heapCell)
open RegExpWord (matcherId)
open RegExpIterator (initial)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code allocate operand operand_effect fires)
variable {h t : World} {x : Row} {s : Text} {r : Reply} {b : Plan} {stream : Stream}
  {p : Program} {phase : Phase} {pad : Padding}

variable {xs : List Row}
abbrev History (q : Stream) := RegExpActions.TurnFlow.Trace (turn q) (fun _ => true)

theorem history_iff :
    (∃ pads, History stream pads phase h xs t) ↔ RegExpExecReuse.Trace stream phase h xs t := by
  induction xs generalizing phase h with
  | nil =>
    constructor
    · rintro ⟨_,run⟩
      obtain ⟨_,rfl⟩ := RegExpActions.TurnFlow.empty.mp run
      exact .nil
    intro ran
    cases ran
    exact ⟨[],RegExpActions.TurnFlow.empty.mpr ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    unfold History
    rw [RegExpActions.TurnFlow.any_cons (consistent stream)]
    constructor
    · rintro ⟨r,first,last⟩
      obtain ⟨call,seen⟩ := flexible_turn.mp first
      exact .cons call seen (ih.mp last)
    intro ok
    cases ok with
    | cons call seen last => exact ⟨_,flexible_turn.mpr ⟨call,seen⟩,ih.mpr last⟩

theorem canonical_history :
    History stream [] phase h xs t ↔ run stream phase h xs = some t := by
  induction xs generalizing phase h with
  | nil =>
    rw [History,RegExpActions.TurnFlow.empty,run]
    exact ⟨fun ⟨_,eq⟩ => congrArg some eq.symm,fun ok => ⟨rfl,(Option.some.inj ok).symm⟩⟩
  | cons x xs ih =>
    rw [History,RegExpActions.TurnFlow.cons (consistent stream),run]
    constructor
    · rintro ⟨r,first,last⟩
      obtain ⟨call,seen⟩ := exact_turn.mp first
      rw [call]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [seen]
      exact ih.mp last
    intro hit
    obtain ⟨r,call,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨_,seen,last⟩ := Assign.bind_some_iff.mp rest
    exact ⟨r,exact_turn.mpr ⟨call,seen⟩,ih.mpr last⟩

end JsProof.Test262.RegExpExecReuse.ReuseFlow
