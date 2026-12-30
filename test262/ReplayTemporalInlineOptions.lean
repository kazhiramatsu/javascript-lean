import ReplayBasis
import Test262TemporalInlineOptions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalInlineOptionsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalInlineOptions.lexAll body | throwError "unsupported temporalInlineOptions token"
  let some p := TemporalInlineOptions.parse ts | throwError "unsupported temporalInlineOptions program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
