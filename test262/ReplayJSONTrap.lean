import ReplayBasis
import JModelJSONHookFile
import Test262JSONTrap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonTrapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONTrap.lexAll body | throwError "unsupported JSON reviver proxy script tokens"
  let some invocation := JSONTrap.parse tokens | throwError "unsupported JSON reviver proxy script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
