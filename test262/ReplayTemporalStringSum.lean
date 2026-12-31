import ReplayBasis
import Test262TemporalStringSum

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalStringSumSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalStringSum.lexAll body | throwError "unsupported temporalStringSum token"
  let some p := TemporalStringSum.parse ts | throwError "unsupported temporalStringSum program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
