import ReplayBasis
import JModelUint8OptionsFile
import Test262Uint8Options

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uint8Options%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Uint8Options.lex body | throwError "unsupported Uint8Options token"
  let some p := Uint8Options.parse ts | throwError "invalid Uint8Options test syntax"
  return Lean.toExpr (ts,p)
