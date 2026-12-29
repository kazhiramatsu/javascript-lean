import ReplayBasis
import Test262IteratorArrayResult

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorArrayResultSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorArrayResult.lexAll body | throwError "unsupported Iterator.toArray and shift script tokens"
  let some invocation := IteratorArrayResult.parse tokens | throwError "unsupported Iterator.toArray and shift script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
