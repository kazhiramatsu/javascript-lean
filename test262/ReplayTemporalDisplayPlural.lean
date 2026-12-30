import ReplayBasis
import Test262TemporalDisplayPlural

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDisplayPluralSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDisplayPlural.lexAll body | throwError "unsupported temporalDisplayPlural token"
  let some p := TemporalDisplayPlural.parse ts | throwError "unsupported temporalDisplayPlural program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
