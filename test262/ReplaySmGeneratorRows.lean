import ReplayBasis
import Test262SmGeneratorRows

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smGeneratorRows%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmGeneratorRows.lex body | throwError "unsupported SmGeneratorRows token"
  let some p := SmGeneratorRows.parse ts | throwError "invalid SmGeneratorRows test syntax"
  return Lean.toExpr (ts,p)
