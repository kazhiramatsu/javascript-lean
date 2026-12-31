import ReplayBasis
import Test262FunctionHeritage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "functionHeritageSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionHeritage.lexAll body | throwError "unsupported function prototype replacement script tokens"
  let some invocation := FunctionHeritage.parse tokens | throwError "unsupported function prototype replacement script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
