import ReplayBasis
import Test262HTMLDDADefaults

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "htmlDDADefaultsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := HTMLDDADefaults.lexAll body | throwError "unsupported HTMLDDA default initialization script tokens"
  let some invocation := HTMLDDADefaults.parse tokens | throwError "unsupported HTMLDDA default initialization script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
