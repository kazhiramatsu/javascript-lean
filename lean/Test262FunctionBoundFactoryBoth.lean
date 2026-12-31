import Test262FunctionBoundFactoryProduced

/-! The same two algorithms are run for all three layers. Only construction capability is observable inside the array algorithms and each invocation has its own fresh projected heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBoundFactory
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ClassDefinition (Callable Constructible)
open Iteration
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

inductive Visits (p : Program) : List V → Prop where
  | done : Visits p []
  | more {k : Layer} : Examined p k → Visits p rest → Visits p (.object k.id::rest)

def Verified (p : Program) :=
  Created ∧ Traversed ∧ Visits p elements

theorem verified {p} (ok : check p = true) : Verified p :=
  ⟨created,traversed,.more (examined ok .bound)
    (.more (examined ok .proxyBound) (.more (examined ok .boundProxy) .done))⟩

end JsProof.Test262.FunctionBoundFactory
