import ReplayBasis
import Test262AnnexEscapeHooks

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "annexEscapeHooks%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexEscapeHooks.lex body | throwError "unsupported AnnexEscapeHooks token"
  let some p := AnnexEscapeHooks.parse ts | throwError "invalid AnnexEscapeHooks test syntax"
  return Lean.toExpr (ts,p)
