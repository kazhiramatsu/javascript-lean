import ReplayBasis
import Test262UsingName

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "usingNameSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UsingName.lexAll body | throwError "unsupported usingName token"
  let some p := UsingName.parse ts | throwError "unsupported usingName script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
