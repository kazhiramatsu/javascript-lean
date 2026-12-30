import ReplayBasis
import Test262SmClassAccessorSyntax

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smClassAccessorSyntax%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmClassAccessorSyntax.lex body | throwError "unsupported SmClassAccessorSyntax token"
  let some p := SmClassAccessorSyntax.parse ts | throwError "invalid SmClassAccessorSyntax test syntax"
  return Lean.toExpr (ts,p)
