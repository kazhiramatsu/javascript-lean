import ReplayBasis
import Test262UsingEval

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "usingEvalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UsingEval.lexAll body | throwError "unsupported usingEval token"
  let some p := UsingEval.parse ts | throwError "unsupported usingEval script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
