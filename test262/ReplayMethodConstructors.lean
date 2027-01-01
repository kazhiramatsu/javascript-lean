import ReplayBasis
import Test262MethodConstructors
import FlowConstructorCheckMethod

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "methodConstructorsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := MethodConstructors.lexAll body | throwError "unsupported 2026 method constructor script tokens"
  let some invocation := MethodConstructors.parse tokens | throwError "unsupported 2026 method constructor script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
