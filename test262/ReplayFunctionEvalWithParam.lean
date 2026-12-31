import ReplayBasis
import Test262FunctionEvalWithParam

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "functionEvalWithParamSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionEvalWithParam.lexAll body | throwError "unsupported eval with parameter script tokens"
  let some invocation := FunctionEvalWithParam.parse tokens | throwError "unsupported eval with parameter script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
