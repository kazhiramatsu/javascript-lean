import ReplayBasis
import JModelIteratorInputsObserve
import Test262IteratorInputs

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorInputsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorInputs.lexAll body | throwError "unsupported iterator guard and receiver script tokens"
  let some invocation := IteratorInputs.parse tokens | throwError "unsupported iterator guard and receiver script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
