import FlowClassStringPatternBuild
import Test262StringPatternObject

/-! Each user method has its own identity and nullary receiver check.
    An object-valued return allocates before trying the next method.
    A throw keeps the state at the corresponding method entry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternMethods.MethodFlow
open Objects
open Flow.Linear (machine effect sequence)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate)
open StringPattern (initial)

def setup (m : Methods) : Code Unit :=
  (allocate (target m)).bind fun _ => (allocate fn).bind fun _ =>
    if m.second.isSome then (allocate fn).bind fun _ => .done () else .done ()

theorem setup_iff {m t} : Flow.Runs machine (setup m) initial () t ↔ t = install m := by
  rw [Flow.Linear.runs_iff]
  dsimp only [setup,install]
  cases m.second.isSome <;> exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

def exitPlan : Exit → OutcomeCode V
  | .primitive d => .done (.normal (.primitive d))
  | .empty => (allocate (proto 0)).bind fun i => .done (.normal (.object i))
  | .thrown d => .done (.throwValue (.primitive d))

theorem exit_effect (b h) : effect (exitPlan b) h = some (run h b) := by
  cases b <;> rfl

def invoke (m : Methods) (f recv : V) (args : List V) : OutcomeCode V :=
  match f with
  | .object i =>
    match body m i with
    | some b =>
      if recv = .object StringPatternMethods.id ∧ args = [] then exitPlan b
      else .blocked "ordinary conversion method"
    | none => StringScripts.StringFlow.dispatch f recv
  | _ => .blocked "not callable"

theorem invoke_effect (m f recv args h) :
    effect (invoke m f recv args) h = call m h f recv args := by
  cases f with
  | object i =>
    dsimp only [invoke,call]
    cases body m i with
    | none => exact StringScripts.StringFlow.dispatch_effect _ _ _ _
    | some b =>
      dsimp only
      rw [guard]
      by_cases good : recv = .object StringPatternMethods.id ∧ args = []
      · rw [ite_eq_left good,ite_eq_left good,exit_effect]
        rfl
      rw [ite_eq_right good,ite_eq_right good]
      rfl
  | _ => rfl

def table (m : Methods) : Flow.Coercion.Methods State Empty Empty :=
  ⟨StringScripts.StringFlow.get,callable m,invoke m⟩

theorem models (m) : Flow.Coercion.Models machine (table m) (ops m).conversion := by
  refine ⟨StringScripts.StringFlow.models.get,fun _ _ => rfl,?_⟩
  intro f recv xs h out t
  rw [Flow.Linear.runs_iff]
  exact (invoke_effect m f recv xs h) ▸ Iff.rfl

end JsProof.Test262.StringPatternMethods.MethodFlow
