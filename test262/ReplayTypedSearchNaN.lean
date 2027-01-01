import ReplayBasis
import Test262TypedSearchNaN
import FlowTypedSearchNaNFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSearchNaNSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSearchNaN.lexAll body | throwError "unsupported typedSearchNaN token"
  let some p := TypedSearchNaN.parse ts | throwError "unsupported typedSearchNaN script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
