import ReplayBasis
import Test262TypedRABCallback
import FlowTypedRABCallbackFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedRABCallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABCallback.lexAll body | throwError "unsupported typedRABCallback token"
  let some p := TypedRABCallback.parse ts | throwError "unsupported typedRABCallback script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
