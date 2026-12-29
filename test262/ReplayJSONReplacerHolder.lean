import ReplayBasis
import Test262JSONReplacerHolder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonReplacerHolderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONReplacerHolder.lexAll body | throwError "unsupported JSON replacer holder script tokens"
  let some invocation := JSONReplacerHolder.parse tokens | throwError "unsupported JSON replacer holder script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
