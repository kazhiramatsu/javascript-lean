import ReplayBasis
import Test262CallMember

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "callMember%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallMember.lex body | throwError "unsupported CallMember token"
  let some p := CallMember.parse ts | throwError "invalid CallMember test syntax"
  return Lean.toExpr (ts,p)
