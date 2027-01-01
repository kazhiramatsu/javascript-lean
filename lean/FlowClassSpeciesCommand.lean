import FlowClassSpeciesObserve

/-! An explicit call slot separates common setup and observations
    from the methods enabled by a particular file grammar. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

abbrev Dispatch := Call → ResultCode V

def Realized (run : Dispatch) : Statement → Prop
  | .invoke _ _ call | .throws _ call => ∀ h, effect (run call) h = call.run h
  | _ => True

def command (run : Dispatch) : Statement → Code Unit
  | .assign fresh id init => (input init).bind (save fresh id)
  | .write r k init => write r k init
  | .define r k init => accessor r k init
  | .revoke name => revoke name
  | .invoke fresh name c => (run c).bind fun
      | .normal v => save fresh name v
      | _ => .blocked "species method threw"
  | .throws kind c => (run c).bind fun out => .read fun t =>
      insist (matchesError t kind out) (.done ())
  | .assertValue obs => (observe obs).bind fun test => insist test (.done ())

theorem command_effect {run s} (valid : Realized run s) (h) :
    effect (command run s) h = (step h s).map receipt := by
  cases s with
  | assign fresh id init =>
    rw [command,step]
    apply Flow.Linear.Gate.value (input_effect init h)
    exact fun v t => save_effect fresh id v t
  | write r k init => exact write_effect r k init h
  | define r k init => exact accessor_effect r k init h
  | revoke id => exact revoke_effect id h
  | invoke fresh id c =>
    rw [command,step]
    rw [Realized] at valid
    apply Flow.Linear.Gate.value (valid h)
    intro result t
    cases result with
    | normal v => exact save_effect fresh id v t
    | _ => rfl
  | throws kind c =>
    rw [command,step]
    rw [Realized] at valid
    apply Flow.Linear.Gate.value (valid h)
    intro out t
    rw [effect]
    dsimp only
    cases matchesError t kind out <;> rfl
  | assertValue obs =>
    rw [command,step]
    apply Flow.Linear.Gate.after (observe_effect obs h)
    intro flag
    cases flag <;> rfl

end JsProof.Test262.SpeciesScripts.SpeciesFlow
