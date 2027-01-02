import ReplayBasis
import JModelTemplateFrozenFile
import Test262TemplateFrozen

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "templateFrozenSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateFrozen.lex body | throwError "unsupported TemplateFrozen Script token"
  let some p := TemplateFrozen.read .sloppy ts | throwError "invalid TemplateFrozen Script test syntax"
  return Lean.toExpr (ts,p)


elab "templateFrozen%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateFrozen.lex body | throwError "unsupported TemplateFrozen Script token"
  let some p := TemplateFrozen.read .both ts | throwError "invalid TemplateFrozen Script test syntax"
  return Lean.toExpr (ts,p)


elab "templateFrozenStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemplateFrozen.lex body | throwError "unsupported TemplateFrozen Script token"
  let some p := TemplateFrozen.read .strict ts | throwError "invalid TemplateFrozen Script test syntax"
  return Lean.toExpr (ts,p)
