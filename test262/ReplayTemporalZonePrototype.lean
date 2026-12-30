import ReplayBasis
import Test262TemporalZonePrototype

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalZonePrototypeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalZonePrototype.lexAll body | throwError "unsupported temporalZonePrototype token"
  let some p := TemporalZonePrototype.parse ts | throwError "unsupported temporalZonePrototype program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
