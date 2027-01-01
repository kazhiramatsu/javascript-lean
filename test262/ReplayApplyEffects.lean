import ReplayBasis
import Test262ApplyEffects
import FlowApplyFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "applyEffectsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ApplyEffects.lexAll body | throwError "unsupported argument-list tokens"
  let some invocation := ApplyEffects.parse tokens | throwError "unsupported argument-list expressions"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
