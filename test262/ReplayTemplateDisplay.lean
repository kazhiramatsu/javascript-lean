import ReplayBasis
import Test262TemplateDisplay

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 42000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "templateDisplay%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateDisplay.lex body | throwError "unsupported TemplateDisplay token"
  let some p := TemplateDisplay.parse ts | throwError "invalid TemplateDisplay test syntax"
  return Lean.toExpr (ts,p)
