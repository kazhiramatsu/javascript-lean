import FlowGeneratorControlPlan
import Test262GeneratorPause

/-!
Resume a suspended flow on the shared request machine. The activation
stores its precise continuation. Host operations only update the memory
component. A thrown value closes the activation in the resulting heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorNext
open Objects Test262 GeneratorControlComposition
open GeneratorControl (Host V Receipt)
open Flow (Plan Runs)
open Flow.Linear (Projection Code)

variable {χ S : Type} {host : Host χ S} {actions : χ → Code S V}
  {s t : GeneratorPause.State χ S} {result : Objects.Completion ObjectId}
  {make : GeneratorPause.Make S} {input : V}

def memory : Projection S (GeneratorPause.State χ S) :=
  Flow.Linear.projection GeneratorPause.State.store (fun s h => {s with store := h})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

abbrev PlanFor (χ S : Type) := Plan (GeneratorPause.State χ S) χ V

def commit (make : GeneratorPause.Make S) (r : Receipt χ S) :
    PlanFor χ S (Objects.Completion ObjectId) :=
  match GeneratorPause.receive make r with
  | none => .blocked "generator yielded a non-object"
  | some (c,u) => .write u (.done c)

def resume (make : GeneratorPause.Make S) (input : V) :
    PlanFor χ S (Objects.Completion ObjectId) :=
  .read fun start =>
    (lower memory (start.phase.continueWith input)).bind (commit make)

theorem committed {r : Receipt χ S} :
    Runs (engine memory actions) (commit make r) s result t ↔
      GeneratorPause.receive make r = some (result,t) := by
  rw [commit]
  cases GeneratorPause.receive make r with
  | none => constructor <;> intro h <;> cases h
  | some pair =>
    cases pair
    constructor
    · intro h; cases h with | write next => cases next; rfl
    · intro h; cases h; exact .write .done

theorem resumed (ok : Fits host actions) (it : Nat) :
    Runs (engine memory actions) (resume make input) s result t ↔
      Generator.Resumed (GeneratorPause.ops host make input it) s ()
        (.object it) (result,t) := by
  rw [resume,Runs.read_iff,Runs.bind_iff,GeneratorPause.resumed_iff]
  constructor
  · rintro ⟨r,_,body,finish⟩
    exact ⟨r,(ok.runs.mp body).1,committed.mp finish⟩
  · rintro ⟨r,body,finish⟩
    exact ⟨r,_,ok.complete body rfl,committed.mpr finish⟩

theorem segment (ok : Fits host actions) :
    Flow.VM.Trace (Flow.Linear.Port.expand memory actions) (Flow.VM.start (resume make input) s)
      (Flow.VM.start (.done result) t) ↔
      GeneratorPause.invoke host make s input = some (result,t) := by
  rw [Flow.VM.execution_iff,GeneratorPause.observed_iff]
  exact (resumed ok 0).trans (GeneratorPause.resumed_iff _)

end JsProof.JSCert.Registered.GeneratorNext
