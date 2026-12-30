import ReplayBasis
import Test262ErmCombined

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "ermCombined%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErmCombined.lex body | throwError "unsupported ErmCombined token"
  let some p := ErmCombined.parse ts | throwError "invalid ErmCombined test syntax"
  let some s := ErmCombined.samples ts p | throwError "no completing ErmCombined trajectory"
  return Lean.ShareCommon.shareCommon (Lean.toExpr s)
