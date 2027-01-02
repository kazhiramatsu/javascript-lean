import ReplayBasis
import JModelTemplateExpressionFile
import Test262TemplateExpressions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "templateExpressions%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateExpressions.lex body | throwError "unsupported TemplateExpressions token"
  let some p := TemplateExpressions.parse ts | throwError "invalid TemplateExpressions test syntax"
  return Lean.toExpr (ts,p)
