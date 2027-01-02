import ReplayBasis
import Test262TypedFilterCut
import FlowTypedFilterCutFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedFilterDraftShrinkSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedFilterCut.lexAll body | throwError "unsupported typedFilterDraftShrink token"
  let some p := TypedFilterCut.parse .draftShrink ts | throwError "unsupported typedFilterDraftShrink script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
