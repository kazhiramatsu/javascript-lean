import ReplayBasis
import Test262SmTargetMethods

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTargetMethods%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTargetMethods.lex body | throwError "unsupported SmTargetMethods token"
  let some p := SmTargetMethods.parse ts | throwError "invalid SmTargetMethods test syntax"
  return Lean.toExpr (ts,p)
