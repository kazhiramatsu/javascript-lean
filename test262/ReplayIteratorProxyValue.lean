import ReplayBasis
import JModelIteratorAbruptFile
import Test262IteratorProxyValue

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProxyValueSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProxyValue.lexAll body | throwError "unsupported iterator result proxy script tokens"
  let some invocation := IteratorProxyValue.parse tokens | throwError "unsupported iterator result proxy script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
