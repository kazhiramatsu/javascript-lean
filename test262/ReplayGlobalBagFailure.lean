import ReplayBasis
import Test262GlobalBagFailure

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "globalBagFailureSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := GlobalBagFailure.lexAll body | throwError "unsupported global descriptor bag failure script tokens"
  let some invocation := GlobalBagFailure.parse tokens | throwError "unsupported global descriptor bag failure script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
