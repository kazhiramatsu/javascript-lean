import ReplayBasis
import Test262TemporalTimeDesignator

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalTimeDesignatorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalTimeDesignator.lexAll body | throwError "unsupported temporalTimeDesignator token"
  let some p := TemporalTimeDesignator.parse ts | throwError "unsupported temporalTimeDesignator program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
