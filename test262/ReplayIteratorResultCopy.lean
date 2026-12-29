import ReplayBasis
import Test262IteratorResultCopy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorResultCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorResultCopy.lexAll body | throwError "unsupported iterator result identity script tokens"
  let some invocation := IteratorResultCopy.parse tokens | throwError "unsupported iterator result identity script"
  let some cut := IteratorResultCopy.propose invocation | throwError "unsupported iterator helper iteration"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation,cut))
