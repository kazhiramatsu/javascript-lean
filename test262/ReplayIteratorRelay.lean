import ReplayBasis
import JModelIteratorRelayFile
import Test262IteratorRelay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorRelaySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorRelay.lexAll body | throwError "unsupported proxied Iterator.from script tokens"
  let some invocation := IteratorRelay.parse tokens | throwError "unsupported proxied Iterator.from script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
