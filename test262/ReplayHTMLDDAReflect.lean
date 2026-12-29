import ReplayBasis
import Test262HTMLDDAReflect

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 7000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "htmlDDAReflectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := HTMLDDAReflect.proposal body
    | throwError "unsupported Reflect.defineProperty segment or boundary"
  return Lean.ShareCommon.shareCommon (Lean.toExpr parts)
