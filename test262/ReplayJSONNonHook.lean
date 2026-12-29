import ReplayBasis
import Test262JSONNonHook

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonNonHookSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONNonHook.lexAll body | throwError "unsupported JSON non-hook script tokens"
  let some invocation := JSONNonHook.parse tokens | throwError "unsupported JSON non-hook script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
