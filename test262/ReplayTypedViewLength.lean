import ReplayBasis
import Test262TypedViewLength
import FlowTypedViewLengthFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedViewLengthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedViewLength.lexAll body | throwError "unsupported typedViewLength token"
  let some p := TypedViewLength.parse ts | throwError "unsupported typedViewLength script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
