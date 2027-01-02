import ReplayBasis
import JModelTemplateTagFile
import Test262TemplateTags

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "templateTagsSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateTags.lex body | throwError "unsupported TemplateTags Script token"
  let some p := TemplateTags.read .sloppy ts | throwError "invalid TemplateTags Script test syntax"
  return Lean.toExpr (ts,p)


elab "templateTags%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateTags.lex body | throwError "unsupported TemplateTags Script token"
  let some p := TemplateTags.read .both ts | throwError "invalid TemplateTags Script test syntax"
  return Lean.toExpr (ts,p)


elab "templateTagsStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateTags.lex body | throwError "unsupported TemplateTags Script token"
  let some p := TemplateTags.read .strict ts | throwError "invalid TemplateTags Script test syntax"
  return Lean.toExpr (ts,p)
