import ReplayBasis
import Test262DirectiveWrite

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "directiveWrite%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DirectiveWrite.lex body | throwError "unsupported DirectiveWrite token"
  let some p := DirectiveWrite.parse ts | throwError "invalid DirectiveWrite test syntax"
  return Lean.toExpr (ts,p)
