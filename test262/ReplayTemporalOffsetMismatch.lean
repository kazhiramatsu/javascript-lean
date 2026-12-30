import ReplayBasis
import Test262TemporalOffsetMismatch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalOffsetMismatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalOffsetMismatch.lexAll body | throwError "unsupported temporalOffsetMismatch token"
  let some p := TemporalOffsetMismatch.parse ts | throwError "unsupported temporalOffsetMismatch program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
