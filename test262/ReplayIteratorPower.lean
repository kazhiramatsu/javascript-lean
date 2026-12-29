import ReplayBasis
import Test262IteratorPower

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorPowerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorPower.lexAll body | throwError "unsupported iterator map exponentiation script tokens"
  let some invocation := IteratorPower.parse tokens | throwError "unsupported iterator map exponentiation script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
