import ReplayBasis
import Test262TemporalStringOption
import FlowTemporalStringOptionFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalStringOptionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalStringOption.lexAll body | throwError "unsupported temporalStringOption token"
  let some p := TemporalStringOption.parse ts | throwError "unsupported temporalStringOption program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
