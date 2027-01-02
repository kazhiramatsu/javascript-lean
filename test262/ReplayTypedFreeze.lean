import ReplayBasis
import Test262TypedFreeze
import FlowTypedFreezeFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "typedFreezeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := TypedFreeze.lexAll body | throwError "unsupported freezing a resizable view script tokens"
  let some invocation := TypedFreeze.parse tokens | throwError "unsupported freezing a resizable view script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
