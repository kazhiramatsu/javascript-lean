import ReplayBasis
import Test262TypedRange
import FlowTypedRangeFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedRangeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRange.lexAll body | throwError "unsupported typedRange token"
  let some p := TypedRange.parse ts | throwError "unsupported typedRange script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
