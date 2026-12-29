import ReplayBasis
import Test262WrapperTag

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "wrapperTagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := WrapperTag.lexAll body | throwError "unsupported wrapper tag script tokens"
  let some invocation := WrapperTag.parse tokens | throwError "unsupported wrapper tag script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
