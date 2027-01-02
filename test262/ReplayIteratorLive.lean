import ReplayBasis
import JModelIteratorLiveFile
import Test262IteratorLive

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorLiveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorLive.lexAll body | throwError "unsupported live Iterator.from methods script tokens"
  let some invocation := IteratorLive.parse tokens | throwError "unsupported live Iterator.from methods script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
