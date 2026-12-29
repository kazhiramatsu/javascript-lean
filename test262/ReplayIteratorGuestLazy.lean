import ReplayBasis
import Test262IteratorGuestLazy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorGuestLazySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorGuestLazy.lexAll body | throwError "unsupported foreign iterator method script tokens"
  let some invocation := IteratorGuestLazy.parse tokens | throwError "unsupported foreign iterator method script"
  let some cut := IteratorGuestLazy.propose invocation | throwError "unsupported iterator helper iteration"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation,cut))
