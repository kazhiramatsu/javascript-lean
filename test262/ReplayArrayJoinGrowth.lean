import ReplayBasis
import JModelArrayJoinGrowthFile
import Test262ArrayJoinGrowth

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayJoinGrowthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayJoinGrowth.lexAll body | throwError "unsupported arrayJoinGrowth token"
  let some p := ArrayJoinGrowth.parse ts | throwError "unsupported arrayJoinGrowth script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
