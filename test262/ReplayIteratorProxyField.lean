import ReplayBasis
import Test262IteratorProxyField

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProxyFieldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProxyField.lexAll body | throwError "unsupported proxy iterator field script tokens"
  let some invocation := IteratorProxyField.parse tokens | throwError "unsupported proxy iterator field script"
  let some cut := IteratorProxyField.propose invocation | throwError "unsupported proxy field transition"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation,cut))
