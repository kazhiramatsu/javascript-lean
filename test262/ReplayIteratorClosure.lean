import ReplayBasis
import JModelIteratorClassFieldFile
import Test262IteratorClosure

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorClosureSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorClosure.lexAll body | throwError "unsupported eager iterator close script tokens"
  let some invocation := IteratorClosure.parse tokens | throwError "unsupported eager iterator close script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
