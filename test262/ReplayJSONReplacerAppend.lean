import ReplayBasis
import Test262JSONReplacerAppend

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonReplacerAppendSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONReplacerAppend.lexAll body | throwError "unsupported JSON replacer append script tokens"
  let some invocation := JSONReplacerAppend.parse tokens | throwError "unsupported JSON replacer append script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
