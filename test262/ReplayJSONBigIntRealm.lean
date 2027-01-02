import ReplayBasis
import JModelJSONBigFile
import Test262JSONBigIntRealm

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonBigIntRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONBigIntRealm.lexAll body | throwError "unsupported JSON foreign BigInt hooks script tokens"
  let some invocation := JSONBigIntRealm.parse tokens | throwError "unsupported JSON foreign BigInt hooks script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
