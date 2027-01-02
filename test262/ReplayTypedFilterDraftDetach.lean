import ReplayBasis
import Test262TypedFilterCut
import FlowTypedFilterCutFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedFilterDraftDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedFilterCut.lexAll body | throwError "unsupported typedFilterDraftDetach token"
  let some p := TypedFilterCut.parse .draftDetach ts | throwError "unsupported typedFilterDraftDetach script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
