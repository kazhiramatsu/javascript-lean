import ReplayBasis
import Test262ArrayFlatTyped
import JModelArrayClient
import JModelFlatTyped

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayFlatTypedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFlatTyped.lexAll body | throwError "unsupported arrayFlatTyped token"
  let some p := ArrayFlatTyped.parse ts | throwError "unsupported arrayFlatTyped script"
  return Lean.toExpr (ts,p)
