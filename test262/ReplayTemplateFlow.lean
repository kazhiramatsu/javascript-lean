import ReplayBasis
import JModelTemplateStreamFile
import Test262TemplateFlow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "templateFlow%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateFlow.lex body | throwError "unsupported TemplateFlow token"
  let some p := TemplateFlow.parse ts | throwError "invalid TemplateFlow test syntax"
  return Lean.toExpr (ts,p)
