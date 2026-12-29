import ReplayBasis
import Test262UsingScope

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "usingScopeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UsingScope.lexAll body | throwError "unsupported usingScope token"
  let some p := UsingScope.parse ts | throwError "unsupported usingScope script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
