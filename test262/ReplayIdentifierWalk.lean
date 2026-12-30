import ReplayBasis
import Test262IdentifierWalk

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "identifierWalk%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IdentifierWalk.lex body | throwError "unsupported IdentifierWalk token"
  let some p := IdentifierWalk.parse ts | throwError "invalid IdentifierWalk test syntax"
  return Lean.toExpr (ts,p)
