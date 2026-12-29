import ReplayBasis
import Test262ReferenceVoid

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "referenceVoid%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ReferenceVoid.lex body | throwError "unsupported ReferenceVoid token"
  let some p := ReferenceVoid.parse ts | throwError "invalid ReferenceVoid test syntax"
  return Lean.toExpr (ts,p)
