import ReplayBasis
import Test262DateReduced

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateReducedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateReduced.lexAll body | throwError "unsupported Date components and zone defaults script tokens"
  let some invocation := DateReduced.parse tokens | throwError "unsupported Date components and zone defaults script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
