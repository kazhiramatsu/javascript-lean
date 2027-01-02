import FlowClassStringCallbackBody

/-! Use the actual argument list and require an undefined receiver only for
    the active replacement function. Returned methods use ordinary dispatch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCallback.CallFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open Values (Text)
open Strings.Replacement (Mode)
variable {h t : World}

def callableAt (fn : ObjectId) (h : World) (v : V) :=
  decide (v = .object fn) || StringScripts.callable h v

def dispatch (fn : ObjectId) (port : Port) (f recv : V) (args : List V) : OutcomeCode V :=
  if f = .object fn then
    if recv = .undef then port args else .blocked "invalid callback receiver"
  else StringScripts.StringFlow.dispatch f recv

def conversion (fn : ObjectId) (port : Port) : Flow.Coercion.Methods State Empty Empty :=
  ⟨StringScripts.StringFlow.get,callableAt fn,dispatch fn port⟩

variable {port : Port} {body : Callback}

theorem dispatch_effect (ok : Implements port body) (fn f recv args h) :
    effect (dispatch fn port f recv args) h =
      (ops fn body).strings.conversion.call h f recv args := by
  dsimp only [dispatch,ops]
  by_cases hit : f = .object fn
  · rw [ite_eq_left hit,ite_eq_left hit]
    by_cases self : recv = .undef
    · rw [ite_eq_left self,ite_eq_left self];exact ok h args
    rw [ite_eq_right self,ite_eq_right self];rfl
  rw [ite_eq_right hit,ite_eq_right hit]
  exact StringScripts.StringFlow.dispatch_effect f recv args h

def methods (fn : ObjectId) (port : Port) : Flow.StringProtocol.Methods State :=
  ⟨⟨conversion fn port,StringScripts.StringFlow.plain.regexp⟩,StringSplit.SplitFlow.primitive⟩

theorem models (ok : Implements port body) (fn) :
    Flow.StringProtocol.Models (methods fn port) (ops fn body) := by
  refine ⟨⟨⟨fun i k => Flow.OrdinaryAccess.get_iff fires i k _ 3,fun _ _ => rfl,?_⟩,
    StringScripts.StringFlow.plain_models.probe⟩,?_⟩
  · intro f recv args h out t
    rw [Flow.Linear.runs_iff]
    exact (dispatch_effect ok fn f recv args h) ▸ Iff.rfl
  intro v k h out t
  rw [Flow.Linear.runs_iff]
  exact (StringSplit.SplitFlow.primitive_effect v k h) ▸ Iff.rfl

end JsProof.Test262.StringCallback.CallFlow
