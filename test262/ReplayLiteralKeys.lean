import ReplayBasis
import Test262LiteralKeys

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "literalKeys%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LiteralKeys.lex body | throwError "unsupported LiteralKeys token"
  let some p := LiteralKeys.parse ts | throwError "invalid LiteralKeys test syntax"
  return Lean.toExpr (ts,p)
