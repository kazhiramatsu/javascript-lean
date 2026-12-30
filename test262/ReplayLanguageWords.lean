import ReplayBasis
import Test262LanguageWords

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "languageWords%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LanguageWords.lex body | throwError "unsupported LanguageWords token"
  let some p := LanguageWords.parse ts | throwError "invalid LanguageWords test syntax"
  return Lean.toExpr (ts,p)
