import ReplayBasis
import Test262TemporalFault

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalFaultSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalFault.lexAll body | throwError "unsupported temporalFault token"
  let some p := TemporalFault.parse ts | throwError "unsupported temporalFault program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
