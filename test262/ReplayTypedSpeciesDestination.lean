import ReplayBasis
import Test262TypedSpeciesDestination
import FlowTypedSpeciesDestinationFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSpeciesDestinationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSpeciesDestination.lexAll body | throwError "unsupported typedSpeciesDestination token"
  let some p := TypedSpeciesDestination.parse ts | throwError "unsupported typedSpeciesDestination script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
