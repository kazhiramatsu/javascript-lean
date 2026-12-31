import Test262ArgumentOwnAttributesRead

/-! Each block creates a fresh, private descriptor domain. Cross-block variables are syntactically excluded. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentOwnAttributes
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

def check := every (fun b => decide (run b = some true))
def Verified (p : Program) := ∀ b ∈ p, b.Valid

theorem verified {p} (ok : check p = true) : Verified p :=
  fun _ mem => valid (of_decide_eq_true (every_member ok _ mem))

end JsProof.Test262.ArgumentOwnAttributes
