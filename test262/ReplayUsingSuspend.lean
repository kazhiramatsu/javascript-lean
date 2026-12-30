import ReplayBasis
import Test262UsingSuspend

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "usingSuspendSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UsingSuspend.lexAll body | throwError "unsupported usingSuspend token"
  let some p := UsingSuspend.parse ts | throwError "unsupported usingSuspend script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
