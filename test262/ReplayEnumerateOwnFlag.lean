import ReplayBasis
import Test262EnumerateOwnFlag

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "enumerateOwnFlagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := EnumerateOwnFlag.lexAll body | throwError "unsupported for-in own flag script tokens"
  let some invocation := EnumerateOwnFlag.parse tokens | throwError "unsupported for-in own flag script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
