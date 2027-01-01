import ReplayBasis
import Test262TypedCallbackLength
import FlowTypedCallbackLengthFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedCallbackLengthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedCallbackLength.lexAll body | throwError "unsupported typedCallbackLength token"
  let some p := TypedCallbackLength.parse ts | throwError "unsupported typedCallbackLength script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
