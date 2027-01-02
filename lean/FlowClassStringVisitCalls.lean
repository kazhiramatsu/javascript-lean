import FlowClassStringVisitBody

/-! Compile the conversion methods with the registry and receiver fixed by setup. Abrupt results carry their own completed update history. -/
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

def methods (ms : Registry) (i : ObjectId) : Flow.Coercion.Methods State Empty Empty :=
  {StringScripts.StringFlow.methods with
    callable := fun h v => (find ms v).isSome || StringScripts.callable h v
    call := dispatch ms i}

def engine (ms : Registry) (i : ObjectId) : Flow.StringPlan.Methods State :=
  ⟨methods ms i,fun _ => .blocked "RegExp detection is unavailable"⟩

theorem models (ms i) : Flow.StringPlan.Models (engine ms i) (ops ms i) := by
  refine ⟨⟨StringScripts.StringFlow.models.get,fun _ _ => rfl,?_⟩,?_⟩
  · intro f self args h r t
    exact dispatch_iff.trans call_iff.symm
  intro _
  exact Flow.Effect.Implements.blocked _

def invoke (x : Frame) (i : ObjectId) (method : Strings.Form) :=
  Flow.StringPlan.compile (engine x.methods i) (ops x.methods i) (method.plan (.object i) [])

theorem invoke_iff {x i method out t} :
    Runs machine (invoke x i method) x.heap out t ↔
      Executes (ops x.methods i) x.heap (method.plan (.object i) []) out ∧ out.heap = t :=
  Flow.StringPlan.run_iff (models x.methods i)

theorem history {x i method out t}
    (step : Runs machine (invoke x i method) x.heap out t) : History x.heap t := by
  obtain ⟨ran,rfl⟩ := invoke_iff.mp step
  exact retained ran

end JsProof.Test262.StringVisit.VisitFlow
