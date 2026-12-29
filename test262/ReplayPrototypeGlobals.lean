import ReplayBasis
import Test262PrototypeGlobals

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "prototypeGlobalsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := PrototypeGlobals.lexAll body | throwError "unsupported prototype globals script tokens"
  let some invocation := PrototypeGlobals.parse tokens | throwError "unsupported prototype globals script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
