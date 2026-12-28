import ReplayBasis
import Test262TemporalObserved

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalObservedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalObserved.lexAll body | throwError "unsupported temporalObserved token"
  let some p := TemporalObserved.parse ts | throwError "unsupported temporalObserved program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
