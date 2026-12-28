import Test262WithCaptureFramesRead
import Test262WithCaptureEffectRead

/-!
Separate the direct eval path from ordinary noStrict Scripts to make code generation an explicit profile decision.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithCapture
open JsProof.Test262.Runtime (Tokens)
open GeneratorMeta (unpack)

abbrev lex := ForInGuard.lex

def ordinary (ts : Tokens) : Option Program :=
  deletion ts <|> readBefore ts <|> readInside ts <|>
    readArgument .parameter ts <|> readArgument .localVar ts <|>
    readArgument .field ts <|> readArgument .outer ts <|>
    shadow ts <|> boxRead ts <|> invalid ts <|> abrupt ts <|> readClose ts

def read (mode : Mode) (ts : Tokens) : Option Program := do
  let p ← match mode with
    | .script => ordinary ts
    | .eval => readOpen ts
  guard (family p = mode)
  pure p

theorem selected {mode ts p} (ok : read mode ts = some p) : family p = mode := by
  cases mode <;> (
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    exact ScopeEval.allowed same)

end JsProof.Test262.WithCapture
