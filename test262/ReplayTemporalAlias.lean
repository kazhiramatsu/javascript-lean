import ReplayBasis
import Test262TemporalAlias

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalAliasSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalAlias.lexAll body | throwError "unsupported temporalAlias token"
  let some p := TemporalAlias.parse ts | throwError "unsupported temporalAlias program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
