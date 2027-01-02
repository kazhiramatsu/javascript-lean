import JModelForInVisit
import FlowForInWalk
import Test262ForInAccumulate

/-!
Two nested-loop bodies. A row runs a fresh cursor over the object it
actually reads. The destructive helper runs its own heap-updating walk
before the outer visit, so the next descriptor is read after deletion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInAccumulateBody
open Test262 Test262.ForInAccumulate
open Flow.Linear (Code effect)
open ForInVisit (World)

def row : ForInCarry.Actions ForInEval.State := fun k =>
  .read fun h => Flow.Linear.fetch (ForInEval.fetch h 0 k) fun
    | .object id =>
      (ForInCarry.walk (ForInVisit.action id true) [] 8 .undef
        (Objects.ForIn.start id)).bind fun r => .done r.2
    | _ => .blocked "expected row object"

theorem row_models : ForInCarry.Models row nested := by
  intro k h
  rw [row,effect,Flow.Linear.lookup,nested]
  cases ForInEval.fetch h 0 k with
  | none => rfl
  | some v =>
    cases v with
    | primitive | symbol => rfl
    | object id =>
      dsimp only [Bind.bind,Option.bind]
      rw [Flow.Linear.sequence,ForInCarry.effect_eq (ForInVisit.models _ _)]
      cases ForInReturn.run (ForInEval.visit id true) [] 8 .undef h (Objects.ForIn.start id)
        <;> rfl

def pruning : Flow.ForInLoop.Actions ForInEval.State := fun k =>
  if startsAtZero k then
    .read fun h => Flow.Linear.fetch (Properties.delete h 0 (.string k)) fun
      | (.normal true,t) => .write t (.done ())
      | _ => .blocked "failed deletion"
  else .done ()

theorem prunes : Flow.ForInLoop.Models pruning deleteKey := by
  intro k h
  rw [pruning,deleteKey]
  cases startsAtZero k with
  | false => rfl
  | true =>
    rw [ite_eq_left (Eq.refl true),Flow.Linear.store_read,Flow.Linear.store_fetch]
    cases Properties.delete h 0 (.string k) with
    | none => rfl
    | some p =>
      obtain ⟨c,t⟩ := p
      cases c with
      | normal b => cases b <;> rfl
      | _ => rfl

def remove : ForInCarry.Actions ForInEval.State := fun k =>
  (Flow.ForInLoop.walk pruning 7 (Objects.ForIn.start 0)).bind fun _ =>
    ForInVisit.action 0 true k

theorem remove_models : ForInCarry.Models remove deleting := by
  intro k h
  rw [remove,Flow.Linear.sequence,Flow.ForInLoop.walk_effect prunes,deleting,erase]
  cases Objects.ForIn.run deleteKey 7 h (Objects.ForIn.start 0) with
  | none => rfl
  | some r => exact ForInVisit.models _ _ k r.2

def actions : Task → ForInCarry.Actions ForInEval.State
  | .grid .. => row
  | .constructed .. => ForInVisit.action 0 true
  | .erasing .. => remove

theorem models (job : Task) : ForInCarry.Models (actions job) (body job) := by
  cases job with
  | grid => exact row_models
  | constructed => exact ForInVisit.models _ _
  | erasing => exact remove_models

end JsProof.JSCert.Registered.ForInAccumulateBody
