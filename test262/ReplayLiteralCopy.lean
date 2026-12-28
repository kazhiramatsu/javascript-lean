import ReplayBasis
import Test262LiteralCopy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "literalCopy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LiteralCopy.lex body | throwError "unsupported LiteralCopy token"
  let some p := LiteralCopy.parse ts | throwError "invalid LiteralCopy test syntax"
  return Lean.toExpr (ts,p)
