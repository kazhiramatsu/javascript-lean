import ReplayBasis
import Test262TypedWindowDiff
import FlowTypedWindowDiffFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedWindowDiffSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedWindowDiff.lexAll body | throwError "unsupported typedWindowDiff token"
  let some p := TypedWindowDiff.parse ts | throwError "unsupported typedWindowDiff script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
