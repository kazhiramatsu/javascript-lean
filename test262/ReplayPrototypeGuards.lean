import ReplayBasis
import Test262PrototypeGuards

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "prototypeGuardsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := PrototypeGuards.lexAll body | throwError "unsupported prototype guards script tokens"
  let some invocation := PrototypeGuards.parse tokens | throwError "unsupported prototype guards script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
