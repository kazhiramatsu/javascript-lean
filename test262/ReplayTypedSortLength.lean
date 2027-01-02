import ReplayBasis
import Test262TypedInPlaceLength
import FlowTypedInPlaceLengthFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSortLengthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedInPlaceLength.lexAll body | throwError "unsupported typedSortLength token"
  let some p := TypedInPlaceLength.parse .sort ts | throwError "unsupported typedSortLength script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
