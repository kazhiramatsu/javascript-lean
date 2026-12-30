import ReplayBasis
import Test262ShadowGate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "shadowGate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ShadowGate.lex body | throwError "unsupported ShadowGate token"
  let some p := ShadowGate.parse ts | throwError "invalid ShadowGate test syntax"
  return Lean.toExpr (ts,p)
