import ReplayBasis
import Test262IteratorForeignWrapper

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorForeignWrapperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorForeignWrapper.lexAll body | throwError "unsupported foreign iterator wrappers script tokens"
  let some invocation := IteratorForeignWrapper.parse tokens | throwError "unsupported foreign iterator wrappers script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
