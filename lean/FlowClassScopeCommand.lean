import FlowClassScopeTemplate
import Test262PrivateScope

/-! A caught event requires an actual private call ending in a fault.
    Missing VM routes and failed lookups cannot discharge assert.throws. -/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ScopeFlow
open Values Objects PrivateScope
open Flow (Runs)
open ClassFlow (ProgramStep)
open Flow.Effect (Implements)


def command : Cmd → WorldStep Event
  | .create name cls => (create name cls).bind fun _ => .done .effect
  | .effect c => (scope fun s => value (invoke s c)).bind fun _ => .done .effect
  | .same expr expected => (scope fun s => observe s expr).bind fun d =>
    if Harness.same d expected then .done (.same d) else .blocked "private result mismatch"
  | .throws c => (scope fun s => invoke s c).bind fun
    | .error why => .done (.caught why)
    | .value _ => .blocked "expected a private access failure"

theorem command_iff {w t : World} {c : Cmd} {event : Event} :
    Runs machine (command c) w event t ↔ Passed w c event t := by
  constructor
  · intro run
    cases c with
    | create =>
      obtain ⟨_,_,make,last⟩ := Runs.bind_iff.mp run
      cases last
      exact .created (create_iff.mp make)
    | effect =>
      obtain ⟨_,_,call,last⟩ := Runs.bind_iff.mp run
      cases last
      obtain ⟨_,ran,rfl⟩ := scope_iff.mp call
      exact .effect (invoke_iff.mp (value_iff.mp ran))
    | same expr expected =>
      obtain ⟨v,_,op,last⟩ := Runs.bind_iff.mp run
      obtain ⟨_,ran,rfl⟩ := scope_iff.mp op
      split at last
      · rename_i same
        obtain rfl := (Harness.same_iff _ _).mp same
        cases last
        exact .same (observe_iff.mp ran)
      · cases last
    | throws =>
      obtain ⟨reply,_,call,last⟩ := Runs.bind_iff.mp run
      obtain ⟨_,ran,rfl⟩ := scope_iff.mp call
      cases reply with
      | value => cases last
      | error =>
        cases last
        exact .caught (invoke_iff.mp ran)
  · intro step
    cases step with
    | created made => exact Runs.bind_iff.mpr ⟨(),_,create_iff.mpr made,.done⟩
    | effect ran =>
      exact Runs.bind_iff.mpr ⟨_,_,scope_iff.mpr
        ⟨_,value_iff.mpr (invoke_iff.mpr ran),rfl⟩,.done⟩
    | same ran =>
      refine Runs.bind_iff.mpr ⟨_,_,scope_iff.mpr ⟨_,observe_iff.mpr ran,rfl⟩,?_⟩
      rw [ite_eq_left ((Harness.same_iff _ _).mpr rfl)]
      exact .done
    | caught ran =>
      exact Runs.bind_iff.mpr ⟨_,_,scope_iff.mpr ⟨_,invoke_iff.mpr ran,rfl⟩,.done⟩

end JsProof.Test262.Classes.ScopeFlow
