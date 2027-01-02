import ReplayBasis
import JModelIteratorFactoryFile
import Test262IteratorBinding

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorBindingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorBinding.lexAll body | throwError "unsupported lazy iterator binding script tokens"
  let some invocation := IteratorBinding.parse tokens | throwError "unsupported lazy iterator binding script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
