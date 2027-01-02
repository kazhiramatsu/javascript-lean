import ReplayBasis
import JModelIteratorAdapterFile
import Test262IteratorAdapt

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorAdaptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorAdapt.lexAll body | throwError "unsupported Iterator.from identity and wrapping script tokens"
  let some invocation := IteratorAdapt.parse tokens | throwError "unsupported Iterator.from identity and wrapping script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
