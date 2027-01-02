import ReplayBasis
import Test262TypedSortStable
import FlowTypedSortStableFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSortStableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSortStable.lexAll body | throwError "unsupported typedSortStable token"
  let some p := TypedSortStable.parse ts | throwError "unsupported typedSortStable script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
