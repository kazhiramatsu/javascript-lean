import ReplayBasis
import Test262TypedLocaleTag
import FlowTypedLocaleTagFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedLocaleTagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedLocaleTag.lexAll body | throwError "unsupported typedLocaleTag token"
  let some p := TypedLocaleTag.parse ts | throwError "unsupported typedLocaleTag script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
