import ReplayBasis
import Test262GlobalConstructor
import FlowGlobalConstructorFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "globalConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := GlobalConstructor.lexAll body | throwError "unsupported standard construction script tokens"
  let some invocation := GlobalConstructor.parse tokens | throwError "unsupported standard construction script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
