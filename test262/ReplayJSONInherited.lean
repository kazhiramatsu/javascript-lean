import ReplayBasis
import JModelJSONPrototypeFile
import Test262JSONInherited

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonInheritedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONInherited.lexAll body | throwError "unsupported JSON prototype reviver script tokens"
  let some invocation := JSONInherited.parse tokens | throwError "unsupported JSON prototype reviver script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
