import FlowClassStringVisitSetup
import FlowClassStringOrderMethods

/-! An inherited closure sees the original instance. The flag write and tick precede evaluation of its body, including a throw or the allocation of another object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

open Flow.Linear (fetching)
open StringSplitOrder.OrderFlow (body body_effect)

def dispatch (ms : Registry) (i : ObjectId) (f self : V) (args : List V) : OutcomeCode V :=
  fetch (find ms f) fun c =>
  insist (decide (self = .object i ∧ args = [])) <|
  .read fun h =>
    fetch (h.extra.read c.flag) fun
    | .primitive (.flag _) => .write (write h c.flag) (body c.result)
    | _ => .blocked "expected a boolean binding"

theorem dispatch_iff {ms i f self args h r t} :
    Runs machine (dispatch ms i f self args) h r t ↔ Called ms i h f self args (r,t) := by
  rw [dispatch,fetching]
  constructor
  · rintro ⟨c,got,rest⟩
    obtain ⟨valid,read⟩ := insisting.mp rest
    obtain ⟨this,empty⟩ := of_decide_eq_true valid
    obtain ⟨value,bound,step⟩ := fetching.mp (Runs.read_iff.mp read)
    cases value with
    | primitive d =>
      cases d with
      | flag b =>
        rw [Runs.write_iff,Flow.Linear.runs_iff,body_effect] at step
        exact ⟨c,b,got,this,empty,bound,(Option.some.inj step).symm⟩
      | _ => cases step
    | _ => cases step
  rintro ⟨c,b,hit,rfl,rfl,read,eq⟩
  refine ⟨c,hit,insisting.mpr ⟨decide_eq_true ⟨rfl,rfl⟩,.read (fetching.mpr
    ⟨.primitive (.flag b),read,.write ?_⟩)⟩⟩
  rw [Flow.Linear.runs_iff,body_effect,eq]

theorem after_throw {ms i f self args h e t}
    (step : Runs machine (dispatch ms i f self args) h (.throwValue e) t) :
    ∃ c, find ms f = some c ∧ Written h t [c.flag] :=
  assigned (call_iff.mpr (dispatch_iff.mp step))

end JsProof.Test262.StringVisit.VisitFlow
