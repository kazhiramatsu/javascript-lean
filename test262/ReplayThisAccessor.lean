import ReplayBasis
import Test262ThisAccessor

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "thisAccessor%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ThisAccessor.lex body | throwError "unsupported ThisAccessor token"
  let some p := ThisAccessor.parse ts | throwError "invalid ThisAccessor test syntax"
  return Lean.toExpr (ts,p)
