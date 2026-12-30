import ReplayBasis
import Test262DerivedReturn

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "derivedReturn%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DerivedReturn.lex body | throwError "unsupported DerivedReturn token"
  let some p := DerivedReturn.parse ts | throwError "invalid DerivedReturn test syntax"
  return Lean.toExpr (ts,p)
