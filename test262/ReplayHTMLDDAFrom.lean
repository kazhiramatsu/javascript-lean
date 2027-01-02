import ReplayBasis
import Test262HTMLDDAFrom
import FlowArrayFromDDAFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "htmlDDAFromSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := HTMLDDAFrom.lexAll body | throwError "unsupported HTMLDDA iterator acquisition script tokens"
  let some invocation := HTMLDDAFrom.parse tokens | throwError "unsupported HTMLDDA iterator acquisition script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
