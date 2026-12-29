import ReplayBasis
import Test262JSONIgnoredKeys

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonIgnoredKeysSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONIgnoredKeys.lexAll body | throwError "unsupported JSON ignored keys script tokens"
  let some invocation := JSONIgnoredKeys.parse tokens | throwError "unsupported JSON ignored keys script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
