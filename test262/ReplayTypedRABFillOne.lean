import ReplayBasis
import Test262TypedRABFillOne
import FlowResizeFillOneFile
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedRABFillOneSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABFillOne.lexAll body | throwError "unsupported typedRABFillOne token"
  let some p := TypedRABFillOne.parse ts | throwError "unsupported typedRABFillOne script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
