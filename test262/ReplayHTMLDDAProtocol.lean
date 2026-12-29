import ReplayBasis
import Test262HTMLDDAProtocol

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "htmlDDAProtocolSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := HTMLDDAProtocol.lexAll body | throwError "unsupported HTMLDDA string hook script tokens"
  let some invocation := HTMLDDAProtocol.parse tokens | throwError "unsupported HTMLDDA string hook script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
