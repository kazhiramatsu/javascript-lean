import ReplayBasis
import Test262TypedInputWidth
import FlowTypedInputWidthFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedInputWidthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedInputWidth.lexAll body | throwError "unsupported typedInputWidth token"
  let some p := TypedInputWidth.parse ts | throwError "unsupported typedInputWidth script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
