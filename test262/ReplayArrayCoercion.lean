import ReplayBasis
import JModelArrayPrimitiveFile
import Test262ArrayPrimitive

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayPrimitiveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayPrimitive.lexAll body | throwError "unsupported arrayPrimitive token"
  let some p := ArrayPrimitive.parse ts | throwError "unsupported arrayPrimitive script"
  return Lean.toExpr (ts,p)
