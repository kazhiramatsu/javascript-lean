import ReplayBasis
import Test262SmEvalSyntax

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smEvalSyntax%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmEvalSyntax.lex body | throwError "unsupported SmEvalSyntax token"
  let some p := SmEvalSyntax.parse ts | throwError "invalid SmEvalSyntax test syntax"
  return Lean.toExpr (ts,p)
