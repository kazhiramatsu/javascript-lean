import ReplayBasis
import Test262TypedSortAdjust

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSortAdjustSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSortAdjust.lexAll body | throwError "unsupported typedSortAdjust token"
  let some p := TypedSortAdjust.parse ts | throwError "unsupported typedSortAdjust script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
