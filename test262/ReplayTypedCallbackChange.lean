import ReplayBasis
import Test262TypedCallbackChange
import FlowTypedCallbackChangeFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedCallbackChangeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCallbackChange.lexAll body | throwError "unsupported typedCallbackChange token"
  let some p := TypedCallbackChange.parse ts | throwError "unsupported typedCallbackChange script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
