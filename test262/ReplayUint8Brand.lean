import ReplayBasis
import JModelUint8BrandFile
import Test262Uint8Brand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uint8Brand%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Uint8Brand.lex body | throwError "unsupported Uint8Brand token"
  let some p := Uint8Brand.parse ts | throwError "invalid Uint8Brand test syntax"
  return Lean.toExpr (ts,p)
