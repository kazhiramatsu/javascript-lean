import FlowClassStringOverrideRestore
import FlowClassStringCreationFile

/-! A successful conversion carries its result across restoration. The checks run on the restored heap even when the result is an object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringOverride.OverrideFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringCoercion (Frame)
open StringCoercion.ScopeFlow (heap)
open StringFactory (keys)

open StringCreation.CreationFlow (verify inspect_trace)

def inspectAfter (p : Program) (old : V) (f : Frame) : Code Unit :=
  (invoke f p.construct p.input).bind fun
  | .normal v =>
    (recoverMethod p.owner old).bind fun _ =>
      Flow.Series.compile (verify v) p.tests
  | _ => .blocked "expected a successful conversion"

theorem inspectAfter_iff {p old f t} :
    Flow.Runs machine (inspectAfter p old f) f.heap () t ↔
      ∃ v h u, StringHint.Applied (realm f) f.heap p.construct p.input.input (.normal v,h) ∧
        Restored p.owner h old u ∧ StringCreation.Inspected v u p.tests t := by
  rw [inspectAfter,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,h,ran,later⟩
    cases out with
    | normal v =>
      obtain ⟨_,u,restored,seen⟩ := Flow.Runs.bind_iff.mp later
      exact ⟨v,h,u,invoke_iff.mp ran,recover_iff.mp restored,inspect_trace.mp seen⟩
    | _ => cases later
  rintro ⟨v,h,u,ran,wrote,seen⟩
  exact ⟨.normal v,h,invoke_iff.mpr ran,.bind (recover_iff.mpr wrote) (inspect_trace.mpr seen)⟩

end JsProof.Test262.StringOverride.OverrideFlow
