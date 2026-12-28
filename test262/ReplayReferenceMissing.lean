import ReplayBasis
import Test262ReferenceMissing

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "referenceMissing%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ReferenceMissing.lex body | throwError "unsupported ReferenceMissing token"
  let some p := ReferenceMissing.parse ts | throwError "invalid ReferenceMissing test syntax"
  return Lean.toExpr (ts,p)
