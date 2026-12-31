import ReplayBasis
import Test262FunctionRestNames

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "functionRestNamesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionRestNames.lexAll body | throwError "unsupported rest parameter bindings script tokens"
  let some invocation := FunctionRestNames.parse tokens | throwError "unsupported rest parameter bindings script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
