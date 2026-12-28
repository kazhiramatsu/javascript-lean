import ReplayBasis
import Test262ReferencePrimitive

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "referencePrimitive%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ReferencePrimitive.lex body | throwError "unsupported ReferencePrimitive token"
  let some p := ReferencePrimitive.parse ts | throwError "invalid ReferencePrimitive test syntax"
  return Lean.toExpr (ts,p)
