import ReplayBasis
import JModelIteratorBorrowFile
import Test262IteratorPass

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorPassSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorPass.lexAll body | throwError "unsupported wrapper pass-through script tokens"
  let some invocation := IteratorPass.parse tokens | throwError "unsupported wrapper pass-through script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
