import ReplayBasis
import Test262IntlDurationOpts

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDurationOptsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDurationOpts.lexAll body | throwError "unsupported intlDurationOpts token"
  let some p := IntlDurationOpts.parse ts | throwError "unsupported intlDurationOpts script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
