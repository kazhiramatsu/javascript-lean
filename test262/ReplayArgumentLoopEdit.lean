import ReplayBasis
import Test262ArgumentLoopEdit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "argumentLoopEditSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ArgumentLoopEdit.lexAll body | throwError "unsupported arguments edit in counted loops script tokens"
  let some invocation := ArgumentLoopEdit.parse tokens | throwError "unsupported arguments edit in counted loops script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
