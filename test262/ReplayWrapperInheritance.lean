import ReplayBasis
import Test262WrapperInheritance

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "wrapperInheritanceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := WrapperInheritance.lexAll body | throwError "unsupported wrapper inheritance script tokens"
  let some invocation := WrapperInheritance.parse tokens | throwError "unsupported wrapper inheritance script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
