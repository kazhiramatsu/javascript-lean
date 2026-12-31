import Test262FunctionComputedNameRead

/-! Every script-level check is interpreted as a SameValue comparison with an independently evaluated name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

def check (p : Program) := (execute p).isSome

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases r : execute p with
  | none => rw [r] at ok;cases ok
  | some u => exact verified_run r

end JsProof.Test262.FunctionComputedName
