import ReplayBasis
import Test262IteratorSymbolWrite

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorSymbolWriteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorSymbolWrite.lexAll body | throwError "unsupported global Symbol assignment and iterator map script tokens"
  let some invocation := IteratorSymbolWrite.parse tokens | throwError "unsupported global Symbol assignment and iterator map script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
