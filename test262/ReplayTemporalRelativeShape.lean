import ReplayBasis
import Test262TemporalRelativeShape

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalRelativeShapeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRelativeShape.lexAll body | throwError "unsupported temporalRelativeShape token"
  let some p := TemporalRelativeShape.parse ts | throwError "unsupported temporalRelativeShape program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
