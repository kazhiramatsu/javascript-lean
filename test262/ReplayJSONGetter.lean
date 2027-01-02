import ReplayBasis
import JModelJSONHookFile
import Test262JSONGetter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonGetterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONGetter.lexAll body | throwError "unsupported JSON reviver getter script tokens"
  let some invocation := JSONGetter.parse tokens | throwError "unsupported JSON reviver getter script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
