import ReplayBasis
import Test262TypedSearchDetach
import FlowTypedSearchFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSearchDetachSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSearchDetach.lexAll body | throwError "unsupported typedSearchDetach token"
  let some p := TypedSearchDetach.parse ts | throwError "unsupported typedSearchDetach script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
