import ReplayBasis
import Test262TypedSpeciesResize
import FlowTypedSpeciesResizeFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSpeciesResizeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSpeciesResize.lexAll body | throwError "unsupported typedSpeciesResize token"
  let some p := TypedSpeciesResize.parse ts | throwError "unsupported typedSpeciesResize script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
