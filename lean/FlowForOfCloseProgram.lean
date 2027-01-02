import FlowForOfCloseChecks
import Test262ForOfClose

/-!
Before running the engine check all initial assertions. On completion
validate the wrapper, the ordered record of initial, body and final
observations, and require at least one final comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfCloseComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open ForOf (Exit Pull Scalar ReturnMethod ReturnResult Final)
open ForOfComposition (Closing Implements Actions Models Execution execution_iff)
open ForOf.Close (Lookup Producer Next Event Probe Seen CleanupFor)
variable {s t : World} {p : Program} {r : Final World}


def counters (w : World) (qs : List Probe) : Query.Op (List Seen) :=
  (isolate w (inspect qs)).bind fun pair => .done pair.1

theorem counters_eq (w : World) (qs : List Probe) :
    Query.eval (counters w qs) = some (ForOf.Close.inspect w qs) := by
  rw [counters,Query.bind,Query.run,inspect_eq]
  rfl

theorem approval (seen : List Seen) :
    Query.eval (approve seen) = some (ForOf.Close.approved seen) := by
  rw [Query.eval,approve_eq];rfl

def evaluate (p : Program) : Query.Op (Final World) :=
  (counters p.start p.pre).bind fun prior =>
    (approve prior).bind fun ok => insist ok
      (ForOfComposition.execute (machine p) [] 1 .undef p.start)

theorem evaluated (p : Program) (r : Final World) :
    Trace (evaluate p) () r () ↔ p.eval = some r := by
  rw [Trace,Query.trace,evaluate,Query.bind,counters_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.bind,approval]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.test,ForOfComposition.execute_eq (model p)]
  rfl

def checkCounters (p : Program) (r : Final World) : Query.Op Unit :=
  (counters p.start p.pre).bind fun before =>
  (counters r.state p.post).bind fun after =>
  (approve (before ++ r.state.observed ++ after)).bind fun ok =>
    insist ok (insist (!p.post.isEmpty) (.done ()))

def observe (p : Program) (r : Final World) : Query.Op Unit :=
  insist (p.scope.accepts r.exit.finish) (checkCounters p r)

theorem observed (p : Program) (r : Final World) :
    Trace (observe p r) () () () ↔ p.valid r = true := by
  rw [Trace,Query.trace,observe,Query.require_iff,checkCounters,Query.bind,counters_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.bind,counters_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.bind,approval]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.require_iff,Query.require_iff,and_iff_left (show Query.eval (.done ()) = some () from rfl),
    ForOf.Close.Plan.valid,
    Bool.and_eq_true,Bool.and_eq_true,and_assoc]
  rfl

def profile : ForOfComposition.Profile Program (Final World) :=
  ⟨ForOf.Close.profile,evaluate,observe,evaluated,observed⟩

end JsProof.Test262.ForOfCloseComposition
