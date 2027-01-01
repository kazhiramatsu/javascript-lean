import FlowClassFreshExpression
import Test262ClassFresh

/-! Both sides of a comparison run before the equality check. A caught
    type error returns the state from the call, including allocations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

def command (p : Fresh.Program) : Fresh.Cmd → Task Event
  | .declare d => (definition d).bind fun _ => .done .effect
  | .bind key e => (value p.factory e).bind fun v =>
    .read fun w => .write (w.bind key v) (.done .effect)
  | .action q => (invoke q).bind fun
    | .normal _ => .done .effect
    | _ => .blocked "method raised an exception"
  | .throws q => (invoke q).bind fun
    | .typeError => .done .caught
    | _ => .blocked "expected TypeError"
  | .compare same left right =>
    (value p.factory left).bind fun x =>
    (value p.factory right).bind fun y =>
    if decide (x = y) = same then .done (.compared same x y)
    else .blocked "comparison failed"

theorem command_iff {p : Fresh.Program} {cmd : Fresh.Cmd} {s t : World} {event : Event} :
    Runs machine (command p cmd) s event t ↔ Fresh.Passed p s cmd event t := by
  constructor
  · intro run
    cases cmd with
    | declare d =>
      obtain ⟨⟨⟩,_,first,last⟩ := Runs.bind_iff.mp run
      cases last
      exact .declare (definition_iff.mp first)
    | bind key e =>
      obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp run
      rw [Runs.read_iff,Runs.write_iff] at last
      cases last
      exact .bind (value_iff.mp first)
    | action q =>
      obtain ⟨out,_,inv,last⟩ := Runs.bind_iff.mp run
      cases out <;> cases last
      exact .action (invocation_iff.mp inv)
    | throws q =>
      obtain ⟨out,_,inv,last⟩ := Runs.bind_iff.mp run
      cases out <;> cases last
      exact .throws (invocation_iff.mp inv)
    | compare same left right =>
      obtain ⟨_,_,l,more⟩ := Runs.bind_iff.mp run
      obtain ⟨_,_,r,last⟩ := Runs.bind_iff.mp more
      split at last <;> cases last
      exact .compared (value_iff.mp l) (value_iff.mp r) (by assumption)
  · intro ok
    cases ok with
    | declare h => exact Runs.bind_iff.mpr ⟨(),_,definition_iff.mpr h,.done⟩
    | bind h => exact Runs.bind_iff.mpr ⟨_,_,value_iff.mpr h,.read (.write .done)⟩
    | action h => exact Runs.bind_iff.mpr ⟨_,_,invocation_iff.mpr h,.done⟩
    | throws h => exact Runs.bind_iff.mpr ⟨_,_,invocation_iff.mpr h,.done⟩
    | compared l r same =>
      refine Runs.bind_iff.mpr ⟨_,_,value_iff.mpr l,
        Runs.bind_iff.mpr ⟨_,_,value_iff.mpr r,?_⟩⟩
      unfold Compared at same
      rw [ite_eq_left same]
      exact .done

end JsProof.Test262.Classes.FreshFlow
