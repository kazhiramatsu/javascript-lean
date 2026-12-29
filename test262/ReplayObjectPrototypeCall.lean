import ReplayBasis
import Test262ObjectPrototypeCall

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "objectPrototypeCallSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ObjectPrototypeCall.lexAll body | throwError "unsupported Object prototype method calls script tokens"
  let some invocation := ObjectPrototypeCall.parse tokens | throwError "unsupported Object prototype method calls script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
