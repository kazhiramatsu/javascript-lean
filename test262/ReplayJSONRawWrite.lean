import ReplayBasis
import Test262JSONRawWrite

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonRawWriteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONRawWrite.lexAll body | throwError "unsupported raw JSON serialization script tokens"
  let some invocation := JSONRawWrite.parse tokens | throwError "unsupported raw JSON serialization script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
