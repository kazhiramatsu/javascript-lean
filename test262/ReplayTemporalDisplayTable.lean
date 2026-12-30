import ReplayBasis
import Test262TemporalDisplayTable

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDisplayTableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDisplayTable.lexAll body | throwError "unsupported temporalDisplayTable token"
  let some p := TemporalDisplayTable.parse ts | throwError "unsupported temporalDisplayTable program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
