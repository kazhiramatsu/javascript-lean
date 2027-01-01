import ReplayBasis
import Test262TypedSearch
import FlowTypedSearchFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSearchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSearch.lexAll body | throwError "unsupported typedSearch token"
  let some p := TypedSearch.parse ts | throwError "unsupported typedSearch script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
