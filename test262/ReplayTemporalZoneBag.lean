import ReplayBasis
import Test262TemporalZoneBag
import FlowTemporalZoneBagFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalZoneBagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalZoneBag.lexAll body | throwError "unsupported temporalZoneBag token"
  let some p := TemporalZoneBag.parse ts | throwError "unsupported temporalZoneBag program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
