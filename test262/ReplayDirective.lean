import ReplayBasis
import Test262Directive

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "directive%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Directive.lex body | throwError "unsupported Directive token"
  let some p := Directive.parse ts | throwError "invalid Directive test syntax"
  return Lean.toExpr (ts,p)
