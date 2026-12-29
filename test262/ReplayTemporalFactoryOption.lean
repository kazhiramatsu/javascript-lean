import ReplayBasis
import Test262TemporalFactoryOption

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalFactoryOptionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalFactoryOption.lexAll body | throwError "unsupported temporalFactoryOption token"
  let some p := TemporalFactoryOption.parse ts | throwError "unsupported temporalFactoryOption program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
