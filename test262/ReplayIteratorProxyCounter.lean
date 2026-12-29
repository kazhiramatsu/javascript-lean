import ReplayBasis
import Test262IteratorProxyCounter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProxyCounterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProxyCounter.lexAll body | throwError "unsupported proxy counter script tokens"
  let some invocation := IteratorProxyCounter.parse tokens | throwError "unsupported proxy counter script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
