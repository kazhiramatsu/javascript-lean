import ReplayBasis
import JModelJSONControlFile
import Test262JSONControlLoop

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonControlLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONControlLoop.lexAll body | throwError "unsupported JSON control loop script tokens"
  let some invocation := JSONControlLoop.parse tokens | throwError "unsupported JSON control loop script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
