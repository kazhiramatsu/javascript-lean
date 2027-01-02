import FlowClassStringDeclaration
import FlowClassStringTrimLoan
import FlowClassStringLink
import Test262StringFunctionText

/-! A host supplies only the text returned by Function.prototype.toString on the freshly allocated function. Every other call goes through the existing conversion and array join methods. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFunctionText.FunctionFlow
open Objects
open Values (Text)
open Flow.Linear (machine effect sequence insist insisting)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode)

def render (source : Text) (callee recv : V) : OutcomeCode V :=
  if callee = .object 39 then
    insist (decide (recv = .object fn)) (.done (.normal (.primitive (.text source))))
  else StringCalls.ArgumentFlow.applyMethod callee recv

theorem render_effect (s h callee recv args) :
    effect (render s callee recv) h = call s h callee recv args := by
  rw [render,call]
  by_cases yes : callee = .object 39
  · rw [ite_eq_left yes,ite_eq_left yes]
    by_cases this : recv = .object fn
    · rw [ite_eq_left this,decide_eq_true this]
      rfl
    rw [ite_eq_right this,decide_eq_false this]
    rfl
  rw [ite_eq_right yes,ite_eq_right yes]
  exact StringCalls.ArgumentFlow.apply_effect ..

def methods (s : Text) : Flow.Coercion.Methods State Empty Empty :=
  {StringCalls.ArgumentFlow.methods with
    callable := fun h v => decide (v = .object 39) || decide (v = .object fn) ||
      StringScripts.callable h v
    call := fun f r _ => render s f r}

def engine (s : Text) : Flow.StringPlan.Methods State :=
  ⟨methods s,StringCalls.CallFlow.engine.regexp⟩

theorem models (s : Text) : Flow.StringPlan.Models (engine s) (ops s) := by
  refine ⟨⟨StringCalls.ArgumentFlow.models.get,fun _ _ => rfl,?_⟩,StringCalls.CallFlow.models.probe⟩
  intro f r args h out t
  rw [Flow.Linear.runs_iff]
  exact (render_effect s h f r args) ▸ Iff.rfl

theorem declares :
    Flow.Runs machine StringOverride.OverrideFlow.allocate start (fn,prototype) heap :=
  StringOverride.OverrideFlow.allocation_iff.mpr allocated

end JsProof.Test262.StringFunctionText.FunctionFlow
