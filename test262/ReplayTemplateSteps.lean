import ReplayBasis
import JModelTemplateStepFile
import Test262TemplateSteps

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "templateSteps%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateSteps.lex body | throwError "unsupported TemplateSteps token"
  let some p := TemplateSteps.parse ts | throwError "invalid TemplateSteps test syntax"
  return Lean.toExpr (ts,p)
