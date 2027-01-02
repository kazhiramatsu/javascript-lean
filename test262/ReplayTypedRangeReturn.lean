import ReplayBasis
import Test262TypedRangeReturn
import FlowTypedRangeReturnFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedRangeReturnSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRangeReturn.lexAll body | throwError "unsupported typedRangeReturn token"
  let some p := TypedRangeReturn.parse ts | throwError "unsupported typedRangeReturn script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
