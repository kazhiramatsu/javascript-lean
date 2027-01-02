import FlowClassStringGateOrigin
import FlowClassStringScopeCall
import Test262StringHint

/-! Number and Boolean wrapper arguments go through the ordinary boxing plan. Retain the actual ToObject event list in the specification. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHint.HintFlow
open Objects
open Flow.Linear (effect machine insist expectTrue Confirms fetch)
open StringScripts (World State)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringCoercion (Frame)
open StringCreation (boxes)

def wrapper (d : Values.Datum) : Code V :=
  (Flow.ObjectWrapper.compile boxes .construct (.primitive d)).bind fun
    | (.normal i,_) => .done (.object i)
    | _ => .blocked "expected a wrapper"

theorem wrapper_iff {d h v t} : Flow.Runs machine (wrapper d) h v t ↔ Boxed h d v t := by
  rw [wrapper,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨out,events⟩,u,ran,last⟩
    cases out with
    | normal i =>
      cases last
      exact ⟨i,events,rfl,Flow.ObjectWrapper.execution_iff.mp (Flow.VM.execution_iff.mpr ran)⟩
    | _ => cases last
  rintro ⟨i,events,rfl,ran⟩
  exact ⟨(.normal i,events),t,Flow.VM.execution_iff.mp (Flow.ObjectWrapper.execution_iff.mpr ran),.done⟩

theorem boxed_iff {h d v t} : box h d = some (v,t) ↔ Boxed h d v t := by
  refine ⟨boxed,?_⟩
  rintro ⟨i,events,rfl,ran⟩
  rw [box,Boxing.run_iff.mpr ran]
  rfl

theorem wrapper_effect (d h) : effect (wrapper d) h = box h d := by
  apply Flow.Linear.effect_of_implements
  intro _ _ _
  rw [wrapper_iff,boxed_iff]

end JsProof.Test262.StringHint.HintFlow
