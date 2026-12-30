import ReplayBasis
import Test262TemporalOverflowReadScript

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalOverflowReadSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalOverflowRead.lexAll body | throwError "unsupported temporalOverflowRead token"
  let some p := TemporalOverflowRead.parse ts | throwError "unsupported temporalOverflowRead program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
