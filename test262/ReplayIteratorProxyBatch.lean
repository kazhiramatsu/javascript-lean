import ReplayBasis
import Test262IteratorProxyBatch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProxyBatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProxyBatch.lexAll body | throwError "unsupported proxy iterator method batch script tokens"
  let some invocation := IteratorProxyBatch.parse tokens | throwError "unsupported proxy iterator method batch script"
  let some cut := IteratorProxyBatch.propose invocation | throwError "unsupported proxy batch trial"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation,cut))
