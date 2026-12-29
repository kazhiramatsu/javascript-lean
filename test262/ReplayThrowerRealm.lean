import ReplayBasis
import Test262ThrowerRealm

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "throwerRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ThrowerRealm.lexAll body | throwError "unsupported cross-realm thrower script tokens"
  let some invocation := ThrowerRealm.parse tokens | throwError "unsupported cross-realm thrower script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
