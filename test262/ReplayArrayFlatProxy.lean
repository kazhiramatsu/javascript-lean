import ReplayBasis
import Test262ArrayFlatProxy
import JModelArrayClient
import JModelFlatProxy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayFlatProxySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFlatProxy.lexAll body | throwError "unsupported arrayFlatProxy token"
  let some p := ArrayFlatProxy.parse ts | throwError "unsupported arrayFlatProxy script"
  return Lean.toExpr (ts,p)
