import FlowClassSpeciesEditMethods
import Test262SpeciesEditLaws

/-! Receiver selection precedes every argument. The cut result is the
    exact constructor target. A failed copy exposes all committed actions. -/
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

def arguments (xs : List Initializer) : Code (List V) :=
  Flow.Events.compile SpeciesScripts.SpeciesFlow.input xs

theorem arguments_effect (xs h) :
    effect (arguments xs) h = SpeciesEdits.arguments h xs :=
  Flow.Linear.Gate.collected (run := SpeciesEdits.arguments) SpeciesScripts.SpeciesFlow.input_effect
    (fun _ => rfl) (fun _ _ _ => rfl) xs h

def call (c : Call) : ResultCode V :=
  .read fun h => fetch (c.receiver.resolve h) fun i =>
    insist (available h i c.borrowed) <|
      (arguments c.arguments).bind fun xs => invoke i xs c.method

theorem call_effect (c h) : effect (call c) h = Call.run h c := by
  rw [call,effect,Call.run]
  apply Reads.visit
  intro i
  apply allowed
  intro _
  apply receiving (arguments_effect c.arguments h)
  exact fun xs t => invoke_effect i xs c.method t

theorem invoked {c h out t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (call c) h)
      (Flow.VM.start (.done out) t) ↔ Called h c (out,t) := by
  rw [Flow.Linear.trace_iff,call_effect,call_iff]

variable {i : ObjectId} {h start t : Realm} {xs : List V} {v : V}

theorem cut_success {m}
    (ran : Runs machine (invoke i xs (.cut m)) h (.normal v) t) :
    ∃ p start, Prepared SpeciesScripts.species h i m xs p start ∧
      Runs machine (Flow.EditSchedule.walk methods p.script) start ⟨.normal (),t,p.script⟩ t ∧
      v = .object p.target ∧ p.script.length ≤ SpeciesScripts.budget := by
  rw [Flow.Linear.runs_iff,invoke_effect,invoke_iff] at ran
  obtain ⟨p,s,ok,seen,eq,limit⟩ := cut_result ran
  exact ⟨p,s,ok,Flow.EditSchedule.forward models seen,eq,limit⟩

theorem allocation_throw
    (failure : Runs machine (SpeciesScripts.SpeciesFlow.allocate i 0) h (.throwValue v) t)
    (args : List V) : Runs machine (invoke i args .concat) h (.throwValue v) t := by
  rw [Flow.Linear.runs_iff,invoke_effect]
  exact concat_abrupt (SpeciesScripts.SpeciesFlow.allocation.mp
    (Flow.VM.execution_iff.mpr failure)) args

theorem interrupted {j k src o d before}
    (prior : Runs machine (Flow.EditSchedule.walk methods before)
      start ⟨.normal (),h,before⟩ h)
    (hit : ArrayEdit.probe (edit SpeciesScripts.species) h src k = some (.normal (some v),t))
    (node : t.node i = some o) (slot : o.own (Assign.indexKey j) = some d)
    (fixed : d.configurable = false) (later : List ArrayEdit.Action) :
    Runs machine (Flow.EditSchedule.walk methods (before ++ .copy src i k j :: later)) start
      ⟨.typeError,t,before ++ [.copy src i k j]⟩ t :=
  Flow.EditSchedule.failure models prior
    ((Flow.EditSchedule.action_iff models (.copy src i k j)).mpr (copy_locked hit node slot fixed))
    (by intro no; cases no) later

end JsProof.Test262.SpeciesEdits.EditFlow
