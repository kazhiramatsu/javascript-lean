import ReplayBasis
import Test262JSONReplacerArguments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonReplacerArgumentsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONReplacerArguments.lexAll body | throwError "unsupported JSON replacer arguments script tokens"
  let some invocation := JSONReplacerArguments.parse tokens | throwError "unsupported JSON replacer arguments script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
