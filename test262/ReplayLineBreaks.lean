import ReplayBasis
import Test262LineBreaks

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "lineBreaks%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LineBreaks.lex body | throwError "unsupported LineBreaks token"
  let some p := LineBreaks.parse ts | throwError "invalid LineBreaks test syntax"
  return Lean.toExpr (ts,p)
