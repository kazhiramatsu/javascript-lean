import ReplayBasis
import Test262DateInstantConstructor

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateInstantConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateInstantConstructor.lexAll body | throwError "unsupported Date instant construction script tokens"
  let some invocation := DateInstantConstructor.parse tokens | throwError "unsupported Date instant construction script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
