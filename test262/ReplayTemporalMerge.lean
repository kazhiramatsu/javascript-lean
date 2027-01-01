import ReplayBasis
import Test262TemporalMerge
import FlowTemporalMergeFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalMergeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalMerge.lexAll body | throwError "unsupported temporalMerge token"
  let some p := TemporalMerge.parse ts | throwError "unsupported temporalMerge program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
