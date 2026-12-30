import ReplayBasis
import Test262UsingLoop

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "usingLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UsingLoop.lexAll body | throwError "unsupported usingLoop token"
  let some p := UsingLoop.parse ts | throwError "unsupported usingLoop script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
