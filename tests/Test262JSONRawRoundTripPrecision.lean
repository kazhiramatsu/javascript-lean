import Test262JSONRawRoundTrip
import Test262Reflexivity

/-! Adjacent inputs at the binary64 precision boundary. The same rounded
value is visible in both callbacks. Only the unchanged source distinguishes
the two original integers. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace JsProof.Test262.JSONRawRoundTrip.Precision
open Values (Number)
open GeneratorMeta (ascii)

def boundary := Number.ofNat 9007199254740992

theorem rounded : readBack (ascii "9007199254740993") =
    some (boundary,9007199254740993) := by kernel_rfl

theorem adjacent : readBack (ascii "9007199254740992") =
    some (boundary,9007199254740992) := by kernel_rfl

theorem reached : Recovered (ascii "9007199254740993") boundary 9007199254740993 :=
  recovered rounded

theorem number_cast : BigIntConversion.invoke (.primitive (.number boundary)) =
    some (.value 9007199254740992) := by kernel_rfl

theorem loss : BigIntConversion.invoke (.primitive (.number boundary)) ≠
    some (.value 9007199254740993) := by
  rw [number_cast]
  intro wrong
  cases wrong

#print axioms JsProof.Test262.JSONRawRoundTrip.Precision.rounded
#print axioms JsProof.Test262.JSONRawRoundTrip.Precision.adjacent
#print axioms JsProof.Test262.JSONRawRoundTrip.Precision.reached
#print axioms JsProof.Test262.JSONRawRoundTrip.Precision.number_cast
#print axioms JsProof.Test262.JSONRawRoundTrip.Precision.loss

end JsProof.Test262.JSONRawRoundTrip.Precision
