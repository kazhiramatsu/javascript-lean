import ReplayBasis
import Test262IteratorGuestHelper

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorGuestHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorGuestHelper.lexAll body | throwError "unsupported borrowed iterator helper script tokens"
  let some invocation := IteratorGuestHelper.parse tokens | throwError "unsupported borrowed iterator helper script"
  let some cut := IteratorGuestHelper.propose invocation | throwError "unsupported iterator helper iteration"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation,cut))
