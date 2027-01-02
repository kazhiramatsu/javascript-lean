import ReplayBasis
import JModelIteratorConsumerFile
import Test262IteratorConsumer

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorConsumerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorConsumer.lexAll body | throwError "unsupported primitive iterator results script tokens"
  let some invocation := IteratorConsumer.parse tokens | throwError "unsupported primitive iterator results script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
