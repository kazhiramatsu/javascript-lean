import ReplayBasis
import JModelConstructFile
import Test262DynamicFunction

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dynamicFunctionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DynamicFunction.lexAll body | throwError "unsupported dynamic function script tokens"
  let some invocation := DynamicFunction.parse tokens | throwError "unsupported dynamic function script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
