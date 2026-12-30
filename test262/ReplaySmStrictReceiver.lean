import ReplayBasis
import Test262SmStrictReceiver

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smStrictReceiver%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmStrictReceiver.lex body | throwError "unsupported SmStrictReceiver token"
  let some p := SmStrictReceiver.parse ts | throwError "invalid SmStrictReceiver test syntax"
  return Lean.toExpr (ts,p)
