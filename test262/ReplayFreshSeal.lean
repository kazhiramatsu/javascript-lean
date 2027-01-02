import ReplayBasis
import JModelFreshSealFile
import Test262FreshSeal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "freshSealSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FreshSeal.lexAll body | throwError "unsupported fresh receiver tokens"
  let some invocation := FreshSeal.parse tokens | throwError "unsupported seal invocation"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
