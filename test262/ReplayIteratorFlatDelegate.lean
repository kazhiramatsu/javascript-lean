import ReplayBasis
import Test262IteratorFlatDelegate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorFlatDelegateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorFlatDelegate.lexAll body | throwError "unsupported flatMap generator delegation script tokens"
  let some invocation := IteratorFlatDelegate.parse tokens | throwError "unsupported flatMap generator delegation script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
