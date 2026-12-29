import ReplayBasis
import Test262ThisReplace

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "thisReplace%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ThisReplace.lex body | throwError "unsupported ThisReplace token"
  let some p := ThisReplace.parse ts | throwError "invalid ThisReplace test syntax"
  return Lean.toExpr (ts,p)
