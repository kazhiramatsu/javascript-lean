import ReplayBasis
import Test262TemporalLocaleFormat

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalLocaleFormatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLocaleFormat.lexAll body | throwError "unsupported temporalLocaleFormat token"
  let some p := TemporalLocaleFormat.parse ts | throwError "unsupported temporalLocaleFormat program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
