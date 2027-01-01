import ReplayBasis
import Test262TypedSpeciesRegionArgs
import FlowTypedSpeciesRegionArgsFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSpeciesRegionArgsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSpeciesRegionArgs.lexAll body | throwError "unsupported typedSpeciesRegionArgs token"
  let some p := TypedSpeciesRegionArgs.parse ts | throwError "unsupported typedSpeciesRegionArgs script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
