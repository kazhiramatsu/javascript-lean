import ReplayBasis
import Test262ClassCaptureArgs

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "classCaptureArgs%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ClassCaptureArgs.lex body | throwError "unsupported ClassCaptureArgs token"
  let some p := ClassCaptureArgs.parse ts | throwError "invalid ClassCaptureArgs test syntax"
  return Lean.toExpr (ts,p)
