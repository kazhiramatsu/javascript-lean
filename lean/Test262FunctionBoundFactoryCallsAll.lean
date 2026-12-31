import Test262FunctionBoundFactoryBoth

/-! Expose a per-receiver statement combining callability, rejection of new and both independently materialized arrays. -/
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

theorem every_receiver {p} (ok : check p = true) (k : Layer) :
    ¬ Constructible k.kind ∧ Rejected k ∧
    callIt k = some (.normal (.primitive (.number .nan)),ready) ∧
    FromReturns k.kind.constructor p.fromArgs ∧ OfReturns k.kind.constructor p.ofArgs :=
  ⟨blocked k,(nonconstructor k).2,invoked k,(examined ok k).1,(examined ok k).2.1⟩

end JsProof.Test262.FunctionBoundFactory
