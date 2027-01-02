import ReplayBasis
import Test262GlobalPrimitive
import FlowGlobalPrimitiveFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "globalPrimitive%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := GlobalPrimitive.lex body | throwError "unsupported GlobalPrimitive token"
  let some p := GlobalPrimitive.parse ts | throwError "invalid GlobalPrimitive test syntax"
  return Lean.toExpr (ts,p)
