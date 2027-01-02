import ReplayBasis
import Test262TypedJoinResize
import Test262TypedJoinGrowth
import FlowTypedJoinGrowthFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedJoinGrowthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedJoinGrowth.lexAll body | throwError "unsupported typedJoinGrowth token"
  let some p := TypedJoinGrowth.parse ts | throwError "unsupported typedJoinGrowth script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
