import ReplayBasis
import Test262TypedCallback
import FlowTypedCallbackFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedCallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCallback.lexAll body | throwError "unsupported typedCallback token"
  let some p := TypedCallback.parse ts | throwError "unsupported typedCallback script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
