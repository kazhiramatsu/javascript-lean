import ReplayBasis
import Test262SearchTrace
import Test262PrototypeChain

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "prototypeChainSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body PrototypeChain.parse | throwError "unsupported prototype chain script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr trace)
