import ReplayBasis
import Test262SmCapturedGc

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smCapturedGc%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmCapturedGc.lex body | throwError "unsupported SmCapturedGc token"
  let some p := SmCapturedGc.parse ts | throwError "invalid SmCapturedGc test syntax"
  return Lean.toExpr (ts,p)
