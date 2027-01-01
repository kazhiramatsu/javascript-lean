import ReplayBasis
import Test262ArrayShadow
import FlowClassShadowFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "arrayShadowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ArrayShadow.lexAll body | throwError "unsupported array shadow script tokens"
  let some invocation := ArrayShadow.parse tokens | throwError "unsupported array shadow script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
