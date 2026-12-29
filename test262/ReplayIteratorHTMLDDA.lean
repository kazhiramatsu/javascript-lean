import ReplayBasis
import Test262IteratorHTMLDDA

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorHTMLDDASnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorHTMLDDA.lexAll body | throwError "unsupported iterator HTMLDDA script tokens"
  let some invocation := IteratorHTMLDDA.parse tokens | throwError "unsupported iterator HTMLDDA script"
  let some cut := IteratorHTMLDDA.propose invocation | throwError "predicate execution failed"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation,cut))
