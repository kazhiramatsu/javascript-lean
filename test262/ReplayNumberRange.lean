import ReplayBasis
import Test262NumberRange

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "numberRangeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := NumberRange.lexAll body | throwError "unsupported number bounds script tokens"
  let some invocation := NumberRange.parse tokens | throwError "unsupported number bounds script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
