import ReplayBasis
import Test262EnumerateOrderMap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "enumerateOrderMapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := EnumerateOrderMap.lexAll body | throwError "unsupported ordinary descriptor map order script tokens"
  let some invocation := EnumerateOrderMap.parse tokens | throwError "unsupported ordinary descriptor map order script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
