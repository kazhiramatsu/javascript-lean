import Test262FunctionStaticNameRead

/-! Whole-program judgment for the tested class-name observations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionStaticName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

def check (p : Program) := (execute p false []).isSome
def Verified (p : Program) := Runs p false []

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases r : execute p false [] with
  | none => rw [r] at ok;cases ok
  | some u => exact runs r

end JsProof.Test262.FunctionStaticName
