import ReplayBasis
import JModelIteratorFinalFile
import Test262IteratorRelease

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorReleaseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorRelease.lexAll body | throwError "unsupported lazy iterator close script tokens"
  let some invocation := IteratorRelease.parse tokens | throwError "unsupported lazy iterator close script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
