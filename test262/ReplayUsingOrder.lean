import ReplayBasis
import Test262UsingOrder

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "usingOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UsingOrder.lexAll body | throwError "unsupported usingOrder token"
  let some p := UsingOrder.parse ts | throwError "unsupported usingOrder script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
