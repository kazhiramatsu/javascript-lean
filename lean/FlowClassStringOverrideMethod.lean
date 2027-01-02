import FlowClassStringOverrideDeclare

/-! Function.prototype.toString remains callable. Its source-dependent result is outside this execution fragment, so the plan blocks instead of continuing with valueOf. -/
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

open StringSplitOrder (Methods)

def dispatch (ms : Methods) (fn recv : V) : OutcomeCode V :=
  if fn = .object 37 then .blocked "pristine function rendering"
  else StringSplitOrder.OrderFlow.dispatch ms fn recv

theorem dispatch_effect (ms fn recv args h) :
    effect (dispatch ms fn recv) h = call ms h fn recv args := by
  rw [dispatch,call]
  by_cases eq : fn = .object 37
  · rw [ite_eq_left eq,ite_eq_left eq]
    rfl
  rw [ite_eq_right eq,ite_eq_right eq]
  exact StringSplitOrder.OrderFlow.dispatch_effect ..

def methods (ms : Methods) : Flow.Coercion.Methods State Empty Empty :=
  {StringSplitOrder.OrderFlow.methods ms with
    callable := fun h fn => decide (fn = .object 37) ||
      (StringSplitOrder.OrderFlow.methods ms).callable h fn
    call := fun fn recv _ => dispatch ms fn recv}

theorem models (ms : Methods) :
    Flow.Coercion.Models machine (methods ms) (realm ⟨initial,ms⟩).ops.conversion := by
  refine ⟨(StringSplitOrder.OrderFlow.models ms).get,fun _ _ => rfl,?_⟩
  intro fn recv args h out t
  rw [Flow.Linear.runs_iff,methods]
  exact (dispatch_effect ms fn recv args h) ▸ Iff.rfl

theorem untouched (ms recv h) :
    (methods ms).callable h (.object 37) = true ∧
    effect ((methods ms).call (.object 37) recv []) h = none := by
  refine ⟨rfl,?_⟩
  exact (dispatch_effect ms _ recv [] h).trans (pristine ms h recv).2

end JsProof.Test262.StringOverride.OverrideFlow
