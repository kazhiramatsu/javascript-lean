import ReplayBasis
import Test262TemporalOffsetTypes

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalOffsetTypesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalOffsetTypes.lexAll body | throwError "unsupported temporalOffsetTypes token"
  let some p := TemporalOffsetTypes.parse ts | throwError "unsupported temporalOffsetTypes program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
