import ReplayBasis
import Test262CallTarget

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "callTarget%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallTarget.lex body | throwError "unsupported CallTarget token"
  let some p := CallTarget.parse ts | throwError "invalid CallTarget test syntax"
  return Lean.toExpr (ts,p)
