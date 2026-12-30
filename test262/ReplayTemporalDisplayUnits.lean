import ReplayBasis
import Test262TemporalDisplayUnits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDisplayUnitsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDisplayUnits.lexAll body | throwError "unsupported temporalDisplayUnits token"
  let some p := TemporalDisplayUnits.parse ts | throwError "unsupported temporalDisplayUnits program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
