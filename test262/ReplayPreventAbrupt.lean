import ReplayBasis
import Test262PreventAbrupt

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "preventAbruptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := PreventAbrupt.lexAll body | throwError "unsupported prevent abrupt script tokens"
  let some invocation := PreventAbrupt.parse tokens | throwError "unsupported prevent abrupt script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
