import ReplayBasis
import Test262ErrorReceiverBag
import FlowErrorBagFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "errorReceiverBagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ErrorReceiverBag.lexAll body | throwError "unsupported error receiver bag script tokens"
  let some invocation := ErrorReceiverBag.parse tokens | throwError "unsupported error receiver bag script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
