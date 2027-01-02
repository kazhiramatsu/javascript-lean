import ReplayBasis
import Test262TypedWindow
import FlowTypedWindowFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedWindowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedWindow.lexAll body | throwError "unsupported typedWindow token"
  let some p := TypedWindow.parse ts | throwError "unsupported typedWindow script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
