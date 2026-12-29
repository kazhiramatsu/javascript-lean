import ReplayBasis
import Test262IteratorMethodPair

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorMethodPairSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorMethodPair.lexAll body | throwError "unsupported interleaved iterator helpers script tokens"
  let some invocation := IteratorMethodPair.parse tokens | throwError "unsupported interleaved iterator helpers script"
  let some cut := IteratorMethodPair.propose invocation | throwError "unsupported iterator helper iteration"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation,cut))
