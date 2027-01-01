import ReplayBasis
import Test262TypedCallbackCount
import FlowTypedCallbackCountFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedCallbackCountSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCallbackCount.lexAll body | throwError "unsupported typedCallbackCount token"
  let some p := TypedCallbackCount.parse ts | throwError "unsupported typedCallbackCount script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
