import ReplayBasis
import Test262TypedInPlaceSurface
import FlowTypedInPlaceSurfaceFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSortPrimitiveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedInPlaceSurface.lexAll body | throwError "unsupported typedSortPrimitive token"
  let some p := TypedInPlaceSurface.parse .primitive ts | throwError "unsupported typedSortPrimitive script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
