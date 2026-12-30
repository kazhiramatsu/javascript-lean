import ReplayBasis
import Test262AnnexEscape

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "annexEscape%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AnnexEscape.lex body | throwError "unsupported AnnexEscape token"
  let some p := AnnexEscape.parse ts | throwError "invalid AnnexEscape test syntax"
  return Lean.toExpr (ts,p)
