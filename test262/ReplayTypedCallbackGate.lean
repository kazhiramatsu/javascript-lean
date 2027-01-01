import ReplayBasis
import Test262TypedCallbackGate
import FlowTypedCallbackGateRun

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedCallbackGateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCallbackGate.lexAll body | throwError "unsupported typedCallbackGate token"
  let some p := TypedCallbackGate.parse ts | throwError "unsupported typedCallbackGate script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
