import ReplayBasis
import Test262TypedSpeciesInherited
import FlowTypedSpeciesInheritedFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSpeciesInheritedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSpeciesInherited.lexAll body | throwError "unsupported typedSpeciesInherited token"
  let some p := TypedSpeciesInherited.parse ts | throwError "unsupported typedSpeciesInherited script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
