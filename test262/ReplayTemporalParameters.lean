import ReplayBasis
import Test262TemporalParameters
import FlowTemporalParametersFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalParametersSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalParameters.lexAll body | throwError "unsupported temporalParameters token"
  let some p := TemporalParameters.parse ts | throwError "unsupported temporalParameters program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
