import ReplayBasis
import Test262IteratorHTMLDDAFilter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorHTMLDDAFilterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorHTMLDDAFilter.lexAll body | throwError "unsupported HTMLDDA filter script tokens"
  let some invocation := IteratorHTMLDDAFilter.parse tokens | throwError "unsupported HTMLDDA filter script"
  let some cut := IteratorHTMLDDAFilter.propose invocation | throwError "filter loop failed"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation,cut))
