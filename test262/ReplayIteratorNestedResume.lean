import ReplayBasis
import Test262IteratorNestedResume

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorNestedResumeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorNestedResume.lexAll body | throwError "unsupported nested iterator helper request script tokens"
  let some invocation := IteratorNestedResume.parse tokens | throwError "unsupported nested iterator helper request script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
