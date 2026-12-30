import ReplayBasis
import Test262TemporalJsonRender

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalJsonRenderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalJsonRender.lexAll body | throwError "unsupported temporalJsonRender token"
  let some p := TemporalJsonRender.parse ts | throwError "unsupported temporalJsonRender program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
