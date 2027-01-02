import ReplayBasis
import JModelTemplateLoopFile
import Test262TemplateCacheLoop

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "templateCacheLoop%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateCacheLoop.lex body | throwError "unsupported TemplateCacheLoop token"
  let some p := TemplateCacheLoop.parse false ts | throwError "invalid TemplateCacheLoop test syntax"
  return Lean.toExpr (ts,p)


elab "templateCacheEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateCacheLoop.lex body | throwError "unsupported TemplateCacheLoop token"
  let some p := TemplateCacheLoop.parse true ts | throwError "invalid TemplateCacheLoop test syntax"
  return Lean.toExpr (ts,p)
