import ReplayBasis
import Test262TypedFilterCut
import FlowTypedFilterCutFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedFilterDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedFilterCut.lexAll body | throwError "unsupported typedFilterDetach token"
  let some p := TypedFilterCut.parse .detach ts | throwError "unsupported typedFilterDetach script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
