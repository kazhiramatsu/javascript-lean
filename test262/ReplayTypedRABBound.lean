import ReplayBasis
import Test262TypedRABBound
import FlowResizeBoundFile
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedRABBoundSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABBound.lexAll body | throwError "unsupported typedRABBound token"
  let some p := TypedRABBound.parse ts | throwError "unsupported typedRABBound script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
