import ReplayBasis
import Test262TemporalDurationReuse

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDurationReuseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDurationReuse.lexAll body | throwError "unsupported temporalDurationReuse token"
  let some p := TemporalDurationReuse.parse ts | throwError "unsupported temporalDurationReuse program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
