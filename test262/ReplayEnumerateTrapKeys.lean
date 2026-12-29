import ReplayBasis
import Test262EnumerateTrapKeys

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "enumerateTrapKeysSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := EnumerateTrapKeys.lexAll body | throwError "unsupported recorded proxy keys script tokens"
  let some invocation := EnumerateTrapKeys.parse tokens | throwError "unsupported recorded proxy keys script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
