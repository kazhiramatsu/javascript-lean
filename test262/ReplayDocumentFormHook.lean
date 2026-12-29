import ReplayBasis
import Test262DocumentFormHook

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "documentFormHookSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DocumentFormHook.lexAll body | throwError "unsupported document form hook script tokens"
  let some invocation := DocumentFormHook.parse tokens | throwError "unsupported document form hook script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
