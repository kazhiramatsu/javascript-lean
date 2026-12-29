import ReplayBasis
import Test262PrototypeInstance

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "prototypeInstanceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := PrototypeInstance.lexAll body | throwError "unsupported prototype instance queries script tokens"
  let some invocation := PrototypeInstance.parse tokens | throwError "unsupported prototype instance queries script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
