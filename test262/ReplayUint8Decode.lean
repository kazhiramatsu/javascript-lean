import ReplayBasis
import JModelUint8DecodeFile
import Test262Uint8Decode

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uint8Decode%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Uint8Decode.lex body | throwError "unsupported Uint8Decode token"
  let some p := Uint8Decode.parse ts | throwError "invalid Uint8Decode test syntax"
  return Lean.toExpr (ts,p)
