import ReplayBasis
import Test262DynamicFormals

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dynamicFormalsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DynamicFormals.lexAll body | throwError "unsupported dynamic formals script tokens"
  let some invocation := DynamicFormals.parse tokens | throwError "unsupported dynamic formals script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
