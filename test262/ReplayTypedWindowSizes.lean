import ReplayBasis
import Test262TypedWindowSizes
import FlowTypedWindowSizesFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedWindowSizesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedWindowSizes.lexAll body | throwError "unsupported typedWindowSizes token"
  let some p := TypedWindowSizes.parse ts | throwError "unsupported typedWindowSizes script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
