import ReplayBasis
import JModelIteratorTrapFile
import Test262IteratorTrap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorTrapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorTrap.lexAll body | throwError "unsupported proxy iterator entry script tokens"
  let some invocation := IteratorTrap.parse tokens | throwError "unsupported proxy iterator entry script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
