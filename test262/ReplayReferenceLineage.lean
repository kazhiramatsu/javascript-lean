import ReplayBasis
import Test262ReferenceLineage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "referenceLineage%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ReferenceLineage.lex body | throwError "unsupported ReferenceLineage token"
  let some p := ReferenceLineage.parse ts | throwError "invalid ReferenceLineage test syntax"
  return Lean.toExpr (ts,p)
