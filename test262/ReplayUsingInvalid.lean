import ReplayBasis
import Test262UsingInvalid

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "usingInvalidSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UsingInvalid.lexAll body | throwError "unsupported usingInvalid token"
  let some p := UsingInvalid.parse ts | throwError "unsupported usingInvalid script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
