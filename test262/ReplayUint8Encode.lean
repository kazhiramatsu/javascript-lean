import ReplayBasis
import JModelUint8EncodeFile
import Test262Uint8Encode

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uint8Encode%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Uint8Encode.lex body | throwError "unsupported Uint8Encode token"
  let some p := Uint8Encode.parse ts | throwError "invalid Uint8Encode test syntax"
  return Lean.toExpr (ts,p)
