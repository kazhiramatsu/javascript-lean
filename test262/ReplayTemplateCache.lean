import ReplayBasis
import JModelTemplateCacheFile
import Test262TemplateCache

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "templateCache%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateCache.lex body | throwError "unsupported TemplateCache token"
  let some p := TemplateCache.parse false ts | throwError "invalid TemplateCache test syntax"
  return Lean.toExpr (ts,p)


elab "templateCacheCompile%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateCache.lex body | throwError "unsupported TemplateCache token"
  let some p := TemplateCache.parse true ts | throwError "invalid TemplateCache test syntax"
  return Lean.toExpr (ts,p)
