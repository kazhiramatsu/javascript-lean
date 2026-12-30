import ReplayBasis
import Test262SmGeneratorObjects

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smGeneratorObjects%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmGeneratorObjects.lex body | throwError "unsupported SmGeneratorObjects token"
  let some p := SmGeneratorObjects.parse ts | throwError "invalid SmGeneratorObjects test syntax"
  return Lean.toExpr (ts,p)
