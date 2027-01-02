import FlowClassStringGuardAccess
import FlowClassStringStart
import FlowClassStringOrderObserve
import Test262StringEntrance

/-! Preserve the state after an early error. For a thrown object the observer uses the real inherited constructor, with effects permitted by the String getter model. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringEntrance.EntranceFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch Confirms)
open Strings.Entrance (Result Failure)
open StringScripts (World operations)
open StringScripts.StringFlow (V Code methods models operand operand_effect arguments_effect harness)
open StringGuard.GuardFlow (resolve resolve_iff)
open Flow.UnicodeSchedule (start start_iff)

open StringSplitOrder.OrderFlow (harness_iff)

def inspect : Failure → Expected → Code Unit
  | .typeError,.typeError | .rangeError,.rangeError => .done ()
  | .thrown (.object i),.harness => harness i
  | _,_ => .blocked "unexpected conversion error"

theorem inspect_iff {error want h t} :
    Runs machine (inspect error want) h () t ↔ Observed h error want ∧ t = h := by
  constructor
  · intro run
    cases error with
    | typeError => cases want <;> cases run; exact ⟨.typeError,rfl⟩
    | rangeError => cases want <;> cases run; exact ⟨.rangeError,rfl⟩
    | thrown v =>
      cases v with
      | object i =>
        cases want with
        | harness =>
          obtain ⟨⟨_,found⟩,last⟩ := harness_iff.mp run
          exact ⟨.harness found,last⟩
        | _ => cases run
      | _ => cases want <;> cases run
  rintro ⟨checked,rfl⟩
  cases checked with
  | harness found => exact harness_iff.mpr ⟨⟨_,found⟩,rfl⟩
  | _ => exact .done

def stopped (v : V) (form : Option V) (want : Expected) : Code Unit :=
  (start StringScripts.StringFlow.methods operations v form).bind fun
  | .stop error => inspect error want
  | .ready .. => .blocked "expected an abrupt completion"

theorem stopped_iff {v form want h t} :
    Runs machine (stopped v form want) h () t ↔
      ∃ e, Strings.Entrance.Stopped operations h v form e t ∧ Observed t e want := by
  rw [stopped,Runs.bind_iff]
  constructor
  · rintro ⟨out,s,invoked,result⟩
    cases out with
    | ready => cases result
    | stop error =>
      obtain ⟨checked,rfl⟩ := inspect_iff.mp result
      exact ⟨_,Strings.Entrance.stopped_iff.mpr ((start_iff (ops := operations) models).mp invoked),checked⟩
  rintro ⟨e,failed,observed⟩
  exact ⟨.stop e,_,(start_iff (ops := operations) models).mpr
    (Strings.Entrance.stopped_iff.mp failed),inspect_iff.mpr ⟨observed,rfl⟩⟩

end JsProof.Test262.StringEntrance.EntranceFlow
