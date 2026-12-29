import ReplayBasis
import Test262IteratorInvalidInner

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorInvalidInnerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorInvalidInner.lexAll body | throwError "unsupported invalid flatMap inner script tokens"
  let some invocation := IteratorInvalidInner.parse tokens | throwError "unsupported invalid flatMap inner script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
