import ReplayBasis
import Test262DateInheritedProperty

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateInheritedPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateInheritedProperty.lexAll body | throwError "unsupported date inherited property script tokens"
  let some invocation := DateInheritedProperty.parse tokens | throwError "unsupported date inherited property script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
