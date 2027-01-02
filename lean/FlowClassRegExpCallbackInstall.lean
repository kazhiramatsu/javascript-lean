import FlowClassRegExpResultCall
import Test262RegExpCallbackBridge

/-! An installed function takes priority over both the current dynamic
    methods and the previous library. The registry is consulted after any
    effects of earlier invocations, even for an old function identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCallback.CallbackFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine)
open Flow.PatternProtocol (Methods Models)
open Flow.Effect (Implements)
open StringScripts (State World)
open StringScripts.StringFlow (V OutcomeCode)

abbrev Handler := V → List V → OutcomeCode V

def enter (m : Methods State Empty Empty) (fn : ObjectId) (p : Handler)
    (v self : V) (args : List V) : OutcomeCode V :=
  if v = Objects.Value.object fn then p self args
  else .read fun h => if dynamic h v then StringScripts.StringFlow.dispatch v self
                       else m.conversion.call v self args

def table (m : Methods State Empty Empty) (fn : ObjectId) (p : Handler) :=
  {m with
    conversion.callable := fun h (v : V) =>
      decide (v = Objects.Value.object fn) || dynamic h v || m.conversion.callable h v
    conversion.call := enter m fn p}

theorem models {m} {lib : Library} (ok : Models machine m lib.exec) (fn : ObjectId) {p : Handler} {act : Action}
    (impl : ∀ self args, Implements machine (p self args) (fun h => act h self args)) :
    Models machine (table m fn p) (install lib fn act).exec := by
  refine ⟨⟨ok.conversion.get,?_,?_⟩,ok.getter,ok.builtin⟩
  · intro h v
    dsimp only [table,install]
    rw [ok.conversion.callable]
  intro v self args h out t
  dsimp only [table,enter,install]
  by_cases first : v = Objects.Value.object fn
  · rw [ite_eq_left first,ite_eq_left first]
    exact impl self args
  rw [ite_eq_right first,ite_eq_right first,Runs.read_iff]
  cases dynamic h v with
  | true => exact StringScripts.StringFlow.models.call v self args
  | false => exact ok.conversion.call v self args

end JsProof.Test262.RegExpCallback.CallbackFlow
