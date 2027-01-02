import ReplayBasis
import JModelIteratorThrownFile
import Test262IteratorInnerThrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorInnerThrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorInnerThrow.lexAll body | throwError "unsupported flatMap inner exception script tokens"
  let some invocation := IteratorInnerThrow.parse tokens | throwError "unsupported flatMap inner exception script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
