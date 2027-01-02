import ReplayBasis
import JModelThisNest
import Test262ThisNest

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "thisNest%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ThisNest.lex body | throwError "unsupported ThisNest token"
  let some p := ThisNest.parse ts | throwError "invalid ThisNest test syntax"
  return Lean.toExpr (ts,p)
