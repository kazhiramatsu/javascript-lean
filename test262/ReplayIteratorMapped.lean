import ReplayBasis
import Test262IteratorMapped

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorMappedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorMapped.lexAll body | throwError "unsupported live mapped iterator script tokens"
  let some invocation := IteratorMapped.parse tokens | throwError "unsupported live mapped iterator script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
