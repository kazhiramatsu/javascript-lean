import ReplayBasis
import Test262FunctionGate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "functionGateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionGate.lexAll body | throwError "unsupported function method gate tokens"
  let some invocation := FunctionGate.parse tokens | throwError "unsupported function method gate"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
