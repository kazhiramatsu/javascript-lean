import ReplayBasis
import JModelUint8FactoryFile
import Test262Uint8Factory

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uint8Factory%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Uint8Factory.lex body | throwError "unsupported Uint8Factory token"
  let some p := Uint8Factory.parse ts | throwError "invalid Uint8Factory test syntax"
  return Lean.toExpr (ts,p)
