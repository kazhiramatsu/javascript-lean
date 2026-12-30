import ReplayBasis
import Test262SmGeneratorJob

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smGeneratorJob%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmGeneratorJob.lex body | throwError "unsupported SmGeneratorJob token"
  let some p := SmGeneratorJob.parse ts | throwError "invalid SmGeneratorJob test syntax"
  return Lean.toExpr (ts,p)
