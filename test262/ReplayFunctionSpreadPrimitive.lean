import ReplayBasis
import Test262FunctionSpreadPrimitive

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "functionSpreadPrimitiveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionSpreadPrimitive.lexAll body | throwError "unsupported call spread iterator result script tokens"
  let some invocation := FunctionSpreadPrimitive.parse tokens | throwError "unsupported call spread iterator result script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
