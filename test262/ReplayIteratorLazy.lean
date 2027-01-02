import ReplayBasis
import JModelIteratorTrialFile
import Test262IteratorLazy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorLazySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorLazy.lexAll body | throwError "unsupported lazy iterator failure script tokens"
  let some invocation := IteratorLazy.parse tokens | throwError "unsupported lazy iterator failure script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
