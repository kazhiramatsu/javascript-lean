import Test262FunctionMembershipParse

/-! The same ordinary prototype is non-callable as a right operand and harmless as a direct receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

theorem non_callable_object :
    instanceOps.Applied initial (.object localFn) (.object empty) (.typeError,initial) ∧
    HasInstance.ResultOf base initial (.object empty) (.object localFn) (.normal false,initial) :=
  ⟨missing.2.2,HasInstance.run_iff.mp (HasInstance.not_callable rfl)⟩

end JsProof.Test262.FunctionMembership
