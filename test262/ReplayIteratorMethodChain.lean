import ReplayBasis
import Test262IteratorMethodChain

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorMethodChainSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorMethodChain.lexAll body | throwError "unsupported iterator method composition script tokens"
  let some invocation := IteratorMethodChain.parse tokens | throwError "unsupported iterator method composition script"
  let some cut := IteratorMethodChain.propose invocation | throwError "unsupported iterator helper iteration"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation,cut))
