import ReplayBasis
import Test262ArrayConcatProxy
import JModelArrayClient
import JModelConcatWalk

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayConcatProxySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayConcatProxy.lexAll body | throwError "unsupported arrayConcatProxy token"
  let some p := ArrayConcatProxy.parse ts | throwError "unsupported arrayConcatProxy script"
  return Lean.toExpr (ts,p)
