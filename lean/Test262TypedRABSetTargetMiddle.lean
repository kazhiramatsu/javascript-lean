import Test262TypedRABSetTargetBlock

/-!
A compact middle interval for exact numeric conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open ForOf.Resize (scalar conversion)
open TypedArrayIndex (exactCell)

set_option exponentiation.threshold 4096
set_option maxHeartbeats 6000000

theorem middle (e : Element) : segment e 29 8 = true := by cases e <;> kernel_rfl
end JsProof.Test262.TypedRABSetTarget
