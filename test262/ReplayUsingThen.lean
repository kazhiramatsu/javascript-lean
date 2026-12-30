import ReplayBasis
import Test262UsingThen

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "usingThenSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UsingThen.lexAll body | throwError "unsupported usingThen token"
  let some p := UsingThen.parse ts | throwError "unsupported usingThen script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
