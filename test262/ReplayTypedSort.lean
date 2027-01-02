import ReplayBasis
import Test262TypedSort
import FlowTypedSortFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSortSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSort.lexAll body | throwError "unsupported typedSort token"
  let some p := TypedSort.parse .identity ts | throwError "unsupported typedSort script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
