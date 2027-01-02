import FlowClassRegExpFlagsObserve

/-! Each assertion runs on the actual completion and checks the log
    bound after reading any exception constructor. The resulting state
    becomes the input to the next command. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlags.AggregateFlow
open Objects
open Values (Text Datum)
open RegExpFlags (Flag)
open Flow.Linear (machine sequence emit fetch insist expectTrue effect_of_implements Confirms)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open StringFlags (accessor prototype)
open PrimitiveHome (key)
open Flow.OrdinaryAccess (get_iff)
open Flow.Linear renaming effect → eval

def checkAt (x : Input) (want : Expected) : Act Unit :=
  (invokePlan x).bind fun out =>
    (expect out want).bind fun _ => .read fun h =>
      expectTrue (decide (h.extra.emitted.length ≤ 9007199254740991))

theorem checkAt_iff {x want h t} : Flow.Runs machine (checkAt x want) h () t ↔
    ∃ result, Invoked h x (result,t) ∧ Observed (result,t) want ∧
      t.extra.emitted.length ≤ 9007199254740991 := by
  rw [checkAt,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,u,ran,inspect⟩
    rw [Flow.Linear.runs_iff,invoke_effect,invoked_iff] at ran
    obtain ⟨_,s,checked,tail⟩ := Flow.Runs.bind_iff.mp inspect
    obtain ⟨seen,rfl⟩ := expect_iff.mp checked
    rw [Flow.Runs.read_iff] at tail
    obtain ⟨ok,rfl⟩ := (Confirms.test _ _).run.mp tail
    exact ⟨v,ran,seen,of_decide_eq_true ok⟩
  rintro ⟨v,ran,seen,bound⟩
  refine ⟨v,t,?_,Flow.Runs.bind_iff.mpr ⟨(),t,expect_iff.mpr ⟨seen,rfl⟩,?_⟩⟩
  · rw [Flow.Linear.runs_iff,invoke_effect,invoked_iff]
    exact ran
  rw [Flow.Runs.read_iff]
  exact (Confirms.test _ _).run.mpr ⟨decide_eq_true bound,rfl⟩

def command : Command → Act Unit
  | .capture => save
  | .bind xs => (receiver (.ordinary xs)).bind fun
    | .object i => .read fun h => .write {h with extra.receiver := some i} (.done ())
    | _ => .blocked "non-object binding"
  | .assign f x => write f x
  | .check x want => checkAt x want

theorem command_iff {x h t} : Flow.Runs machine (command x) h () t ↔ Step h x t := by
  cases x with
  | capture =>
    rw [command,Flow.Linear.Commands.exact_run (save_effect _),capture_iff]
    exact ⟨Step.capture,fun yes => by cases yes; assumption⟩
  | assign f arg =>
    rw [command,Flow.Linear.Commands.exact_run (write_effect ..),assigned_iff]
    exact ⟨Step.assign,fun yes => by cases yes; assumption⟩
  | bind xs =>
    rw [command,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨v,t,first,rest⟩
      rw [Flow.Linear.runs_iff,receiver_effect,evaluated_iff] at first
      cases v with
      | object i =>
        rw [Flow.Linear.runs_iff] at rest
        cases rest
        exact .bind first
      | _ => cases rest
    intro ok
    cases ok with
    | @bind _ i _ seen =>
      refine ⟨.object i,_,?_,.read (.write .done)⟩
      rw [Flow.Linear.runs_iff,receiver_effect,evaluated_iff]
      exact seen
  | check x want =>
    rw [command,checkAt_iff]
    refine ⟨fun ⟨v,ran,seen,bound⟩ => .check ran seen bound,?_⟩
    intro ok
    cases ok with
    | check ran seen bound => exact ⟨_,ran,seen,bound⟩

end JsProof.Test262.RegexpFlags.AggregateFlow
