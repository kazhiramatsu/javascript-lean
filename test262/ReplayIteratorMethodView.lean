import ReplayBasis
import Test262IteratorMethodView

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorMethodViewSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorMethodView.lexAll body | throwError "unsupported iterator method view script tokens"
  let some invocation := IteratorMethodView.parse tokens | throwError "unsupported iterator method view script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
