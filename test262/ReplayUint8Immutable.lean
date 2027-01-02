import ReplayBasis
import JModelImmutableUint8File
import Test262Uint8Immutable

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uint8Immutable%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Uint8Immutable.lex body | throwError "unsupported Uint8Immutable token"
  let some p := Uint8Immutable.parse ts | throwError "invalid Uint8Immutable test syntax"
  return Lean.toExpr (ts,p)
