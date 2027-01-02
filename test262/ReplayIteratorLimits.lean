import ReplayBasis
import JModelIteratorBudgetFile
import Test262IteratorLimits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorLimitsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorLimits.lexAll body | throwError "unsupported iterator count limits script tokens"
  let some invocation := IteratorLimits.parse tokens | throwError "unsupported iterator count limits script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
