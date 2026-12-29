import ReplayBasis
import Test262DateObjectIdentity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateObjectIdentitySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateObjectIdentity.lexAll body | throwError "unsupported date object identity script tokens"
  let some invocation := DateObjectIdentity.parse tokens | throwError "unsupported date object identity script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
