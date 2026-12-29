import ReplayBasis
import Test262DateArgumentThrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateArgumentThrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateArgumentThrow.lexAll body | throwError "unsupported Throwing Date primitive hooks script tokens"
  let some invocation := DateArgumentThrow.parse tokens | throwError "unsupported Throwing Date primitive hooks script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
