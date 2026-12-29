import ReplayBasis
import Test262TemporalDefault

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDefaultSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDefault.lexAll body | throwError "unsupported temporalDefault token"
  let some p := TemporalDefault.parse ts | throwError "unsupported temporalDefault program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
