import ReplayBasis
import Test262ShadowGlobals

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "shadowGlobals%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ShadowGlobals.lex body | throwError "unsupported ShadowGlobals token"
  let some p := ShadowGlobals.parse ts | throwError "invalid ShadowGlobals test syntax"
  return Lean.toExpr (ts,p)
