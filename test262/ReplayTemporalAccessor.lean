import ReplayBasis
import Test262TemporalAccessor
import FlowTemporalAccessorFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalAccessorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalAccessor.lexAll body | throwError "unsupported temporalAccessor token"
  let some p := TemporalAccessor.parse ts | throwError "unsupported temporalAccessor program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
