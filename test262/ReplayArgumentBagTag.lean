import ReplayBasis
import Test262ArgumentBagTag

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "argumentBagTagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ArgumentBagTag.lexAll body | throwError "unsupported arguments bag tag script tokens"
  let some invocation := ArgumentBagTag.parse tokens | throwError "unsupported arguments bag tag script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
