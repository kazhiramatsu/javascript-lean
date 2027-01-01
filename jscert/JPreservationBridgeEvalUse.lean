import JPreservationBridgeEvalExamples
import JPreservationBridgeForUse
import JPreservationBridgeWithUse
import JPreservationEquivalence

/-!
The original script replay and all source-bound classifications still
apply. Each matched assertion additionally has a direct eval run using
its parsed text, with the same agreement or disagreement at that index.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262.Completions (Assertion Observation)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {strict : Bool} {tests : List Assertion} {events : List Observation}

theorem Counted.eval_all (cfg : Input)
    (h : Counted.complete.Each cfg strict tests events) :
    Direct.Each Counted.complete cfg strict tests events :=
  Direct.Lift.each (Direct.counted execution_projects) h

theorem WithScopes.eval_all (cfg : Input)
    (h : WithScopes.complete.Each cfg false tests events) :
    Direct.Each WithScopes.complete cfg false tests events :=
  Direct.Lift.each (Direct.sloppy execution_projects) h

end JsProof.JSCert.Typed.Invariant.Script.Comparison
