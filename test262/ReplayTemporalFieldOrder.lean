import ReplayBasis
import Test262TemporalFieldOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalFieldOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalFieldOrder.lexAll body | throwError "unsupported temporalFieldOrder token"
  let some p := TemporalFieldOrder.parse ts | throwError "unsupported temporalFieldOrder program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
