import ReplayBasis
import Test262DerivedThis

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "derivedThis%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DerivedThis.lex body | throwError "unsupported DerivedThis token"
  let some p := DerivedThis.parse ts | throwError "invalid DerivedThis test syntax"
  return Lean.toExpr (ts,p)
