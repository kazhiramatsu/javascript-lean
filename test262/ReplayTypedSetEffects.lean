import ReplayBasis
import Test262TypedSetEffects
import FlowTypedSetEffectsFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSetEffectsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSetEffects.lexAll body | throwError "unsupported typedSetEffects token"
  let some p := TypedSetEffects.parse ts | throwError "unsupported typedSetEffects script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
