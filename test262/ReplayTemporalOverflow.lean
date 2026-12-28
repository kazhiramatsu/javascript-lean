import ReplayBasis
import Test262TemporalOverflow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalOverflowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalOverflow.lexAll body | throwError "unsupported temporalOverflow token"
  let some p := TemporalOverflow.parse ts | throwError "unsupported temporalOverflow program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
