import ReplayBasis
import Test262TypedImmutableSpecies
import FlowTypedImmutableSpeciesFile
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedImmutableSpeciesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedImmutableSpecies.lexAll body | throwError "unsupported typedImmutableSpecies token"
  let some p := TypedImmutableSpecies.parse ts | throwError "unsupported typedImmutableSpecies script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
