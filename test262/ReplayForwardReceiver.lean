import ReplayBasis
import JModelReceiverFile
import Test262ForwardReceiver

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "forwardReceiverSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ForwardReceiver.lexAll body | throwError "unsupported receiver dispatch tokens"
  let some invocation := ForwardReceiver.parse tokens | throwError "unsupported receiver dispatch"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
