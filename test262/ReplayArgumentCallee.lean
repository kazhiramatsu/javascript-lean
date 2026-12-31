import ReplayBasis
import Test262ArgumentCallee

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "argumentCalleeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ArgumentCallee.lexAll body | throwError "unsupported arguments caller and callee script tokens"
  let some invocation := ArgumentCallee.parse tokens | throwError "unsupported arguments caller and callee script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
