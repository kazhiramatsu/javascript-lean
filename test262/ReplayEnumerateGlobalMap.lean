import ReplayBasis
import Test262EnumerateGlobalMap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "enumerateGlobalMapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := EnumerateGlobalMap.lexAll body | throwError "unsupported global own-name membership script tokens"
  let some invocation := EnumerateGlobalMap.parse tokens | throwError "unsupported global own-name membership script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
