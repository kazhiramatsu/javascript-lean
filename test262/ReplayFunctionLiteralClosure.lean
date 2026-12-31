import ReplayBasis
import Test262FunctionLiteralClosure

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "functionLiteralClosureSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionLiteralClosure.lexAll body | throwError "unsupported literal function capture script tokens"
  let some invocation := FunctionLiteralClosure.parse tokens | throwError "unsupported literal function capture script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
