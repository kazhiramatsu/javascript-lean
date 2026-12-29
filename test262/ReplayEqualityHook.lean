import ReplayBasis
import Test262EqualityHook

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "equalityHook%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EqualityHook.lex body | throwError "unsupported EqualityHook token"
  let some p := EqualityHook.parse ts | throwError "invalid EqualityHook test syntax"
  return Lean.toExpr (ts,p)
