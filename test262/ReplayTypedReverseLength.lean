import ReplayBasis
import Test262TypedInPlaceLength
import FlowTypedInPlaceLengthFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedReverseLengthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedInPlaceLength.lexAll body | throwError "unsupported typedReverseLength token"
  let some p := TypedInPlaceLength.parse .reverse ts | throwError "unsupported typedReverseLength script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
