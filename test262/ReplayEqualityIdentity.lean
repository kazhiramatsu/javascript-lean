import ReplayBasis
import Test262EqualityIdentity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "equalityIdentity%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EqualityIdentity.lex body | throwError "unsupported EqualityIdentity token"
  let some p := EqualityIdentity.parse ts | throwError "invalid EqualityIdentity test syntax"
  return Lean.toExpr (ts,p)
