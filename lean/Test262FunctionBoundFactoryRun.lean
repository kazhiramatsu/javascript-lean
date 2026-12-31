import Test262FunctionBoundFactoryRead

/-! Selecting a different error constructor cannot support a successful proof even if all array elements match. -/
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

theorem exact_class {p} (ok : check p = true) : p.typeError = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2

end JsProof.Test262.FunctionBoundFactory
