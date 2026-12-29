import ReplayBasis
import Test262WrapperBindings

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "wrapperBindingsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := WrapperBindings.lexAll body | throwError "unsupported wrapper bindings script tokens"
  let some invocation := WrapperBindings.parse tokens | throwError "unsupported wrapper bindings script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
