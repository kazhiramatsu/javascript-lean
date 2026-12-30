import ReplayBasis
import Test262NumericHooks

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numericHooks%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumericHooks.lex body | throwError "unsupported NumericHooks token"
  let some p := NumericHooks.parse ts | throwError "invalid NumericHooks test syntax"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
