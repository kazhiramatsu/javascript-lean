import ReplayBasis
import Test262IteratorProxyMap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProxyMapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProxyMap.lexAll body | throwError "unsupported proxy iterator map script tokens"
  let some invocation := IteratorProxyMap.parse tokens | throwError "unsupported proxy iterator map script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
